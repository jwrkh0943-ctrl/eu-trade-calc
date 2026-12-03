/* Minimal QR Code encoder — byte mode, versions 1–10, ECC L/M.
   ISO/IEC 18004; same tables and layout as the reference encoders (Arase/qrcode-generator). */
(function (root) {
  'use strict';

  /* ---- GF(256) ---- */
  var EXP = new Array(256), LOG = new Array(256);
  (function () {
    for (var i = 0; i < 8; i++) EXP[i] = 1 << i;
    for (var i = 8; i < 256; i++) EXP[i] = EXP[i - 4] ^ EXP[i - 5] ^ EXP[i - 6] ^ EXP[i - 8];
    for (var i = 0; i < 255; i++) LOG[EXP[i]] = i;
  })();
  function gmul(a, b) { if (a === 0 || b === 0) return 0; return EXP[(LOG[a] + LOG[b]) % 255]; }

  /* ---- RS blocks: version -> {ec, blocks:[[count,dataCodewords],...]} ---- */
  var RS = {
    1:  { L: [7,  [[1, 19]]],           M: [10, [[1, 16]]] },
    2:  { L: [10, [[1, 34]]],           M: [16, [[1, 28]]] },
    3:  { L: [15, [[1, 55]]],           M: [26, [[1, 44]]] },
    4:  { L: [20, [[1, 80]]],           M: [18, [[2, 32]]] },
    5:  { L: [26, [[1, 108]]],          M: [24, [[2, 43]]] },
    6:  { L: [18, [[2, 68]]],           M: [16, [[4, 27]]] },
    7:  { L: [20, [[2, 78]]],           M: [18, [[4, 31]]] },
    8:  { L: [24, [[2, 97]]],           M: [22, [[2, 38], [2, 39]]] },
    9:  { L: [30, [[2, 116]]],          M: [22, [[3, 36], [2, 37]]] },
    10: { L: [18, [[2, 68], [2, 69]]],  M: [26, [[4, 43], [1, 44]]] }
  };

  var ALIGN = {
    1: [], 2: [6, 18], 3: [6, 22], 4: [6, 26], 5: [6, 30], 6: [6, 34],
    7: [6, 22, 38], 8: [6, 24, 42], 9: [6, 26, 46], 10: [6, 28, 50]
  };

  function utf8(str) {
    var out = [], i, c;
    for (i = 0; i < str.length; i++) {
      c = str.charCodeAt(i);
      if (c < 0x80) out.push(c);
      else if (c < 0x800) { out.push(0xC0 | (c >> 6), 0x80 | (c & 63)); }
      else if (c >= 0xD800 && c <= 0xDBFF) {
        var c2 = str.charCodeAt(++i);
        var cp = 0x10000 + ((c - 0xD800) << 10) + (c2 - 0xDC00);
        out.push(0xF0 | (cp >> 18), 0x80 | ((cp >> 12) & 63), 0x80 | ((cp >> 6) & 63), 0x80 | (cp & 63));
      } else { out.push(0xE0 | (c >> 12), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63)); }
    }
    return out;
  }

  function dataCodewords(v, ecc) {
    var b = RS[v][ecc][1], n = 0;
    for (var i = 0; i < b.length; i++) n += b[i][0] * b[i][1];
    return n;
  }

  /* ---- polynomials ---- */
  function polyMul(a, b) {
    var out = new Array(a.length + b.length - 1).fill(0);
    for (var i = 0; i < a.length; i++) for (var j = 0; j < b.length; j++) out[i + j] ^= gmul(a[i], b[j]);
    return out;
  }
  function genPoly(ec) {
    var g = [1];
    for (var i = 0; i < ec; i++) g = polyMul(g, [1, EXP[i]]);
    return g;
  }
  function rsEcc(data, ec) {
    var g = genPoly(ec), res = data.slice();
    for (var i = 0; i < ec; i++) res.push(0);
    for (var i = 0; i < data.length; i++) {
      var f = res[i];
      if (f === 0) continue;
      for (var j = 0; j < g.length; j++) res[i + j] ^= gmul(g[j], f);
    }
    return res.slice(data.length);
  }

  function BCH(data, poly, bits, mask) {
    var d = data << bits;
    function digit(x) { var n = 0; while (x !== 0) { n++; x >>>= 1; } return n; }
    while (digit(d) - digit(poly) >= 0) d ^= poly << (digit(d) - digit(poly));
    return ((data << bits) | d) ^ (mask || 0);
  }

  var G15 = 0x537, G18 = 0x1F25, G15_MASK = 0x5412;
  var ECC_BITS = { L: 1, M: 0 };

  function build(text, ecc, forceVersion, forceMask) {
    var bytes = utf8(String(text)), v, i, j;
    for (v = forceVersion || 1; v <= 10; v++) {
      var need = 4 + ((v < 10) ? 8 : 16) + bytes.length * 8;
      if (need <= dataCodewords(v, ecc) * 8) break;
    }
    if (v > 10) throw new Error('QR data too long for version 10 (' + bytes.length + ' bytes)');

    var capacity = dataCodewords(v, ecc) * 8;
    var bits = [];
    function push(val, len) { for (var k = len - 1; k >= 0; k--) bits.push((val >>> k) & 1); }
    push(4, 4);
    push(bytes.length, v < 10 ? 8 : 16);
    for (i = 0; i < bytes.length; i++) push(bytes[i], 8);
    for (i = 0; i < 4 && bits.length < capacity; i++) bits.push(0);
    while (bits.length % 8 !== 0) bits.push(0);
    var pads = [0xEC, 0x11], k = 0;
    while (bits.length < capacity) push(pads[k++ % 2], 8);

    var dataCw = [];
    for (i = 0; i < bits.length; i += 8) {
      var b = 0;
      for (j = 0; j < 8; j++) b = (b << 1) | bits[i + j];
      dataCw.push(b);
    }

    var spec = RS[v][ecc], ecLen = spec[0], groups = spec[1];
    var blocks = [], p = 0, maxData = 0;
    for (i = 0; i < groups.length; i++) {
      for (j = 0; j < groups[i][0]; j++) {
        var d = dataCw.slice(p, p + groups[i][1]);
        p += groups[i][1];
        blocks.push({ data: d, ec: rsEcc(d, ecLen) });
        if (d.length > maxData) maxData = d.length;
      }
    }
    var out = [];
    function inter(ofs, len) {
      for (var i2 = 0; i2 < len; i2++) for (var b2 = 0; b2 < blocks.length; b2++) {
        var arr = ofs === 0 ? blocks[b2].data : blocks[b2].ec;
        if (i2 < arr.length) out.push(arr[i2]);
      }
    }
    inter(0, maxData); inter(1, ecLen);

    var size = 17 + 4 * v;
    var mods = [], reserved = [];
    for (i = 0; i < size; i++) { mods.push(new Array(size).fill(false)); reserved.push(new Array(size).fill(false)); }

    function setFn(r, c, dark) { if (r < 0 || c < 0 || r >= size || c >= size) return; mods[r][c] = !!dark; reserved[r][c] = true; }

    /* finders + separators */
    function finder(r0, c0) {
      for (var r = -1; r <= 7; r++) for (var c = -1; c <= 7; c++) {
        var rr = r0 + r, cc = c0 + c;
        if (rr < 0 || cc < 0 || rr >= size || cc >= size) continue;
        var dark = (r >= 0 && r <= 6 && (c === 0 || c === 6)) ||
                   (c >= 0 && c <= 6 && (r === 0 || r === 6)) ||
                   (r >= 2 && r <= 4 && c >= 2 && c <= 4);
        setFn(rr, cc, dark);
      }
    }
    finder(0, 0); finder(0, size - 7); finder(size - 7, 0);

    /* alignment (before timing: the timing line is interrupted by alignment patterns) */
    var ap = ALIGN[v];
    for (i = 0; i < ap.length; i++) for (j = 0; j < ap.length; j++) {
      var r0 = ap[i], c0 = ap[j];
      if (reserved[r0][c0]) continue;
      for (var r = -2; r <= 2; r++) for (var c = -2; c <= 2; c++) {
        setFn(r0 + r, c0 + c, Math.max(Math.abs(r), Math.abs(c)) !== 1);
      }
    }

    /* timing */
    for (i = 8; i < size - 8; i++) {
      if (!reserved[6][i]) setFn(6, i, i % 2 === 0);
      if (!reserved[i][6]) setFn(i, 6, i % 2 === 0);
    }

    /* reserve format + version areas */
    for (i = 0; i <= 8; i++) { if (!reserved[8][i]) setFn(8, i, false); if (!reserved[i][8]) setFn(i, 8, false); }
    for (i = 0; i < 8; i++) { setFn(8, size - 1 - i, false); setFn(size - 1 - i, 8, false); }
    setFn(size - 8, 8, true);   /* dark module */

    if (v >= 7) {
      var vbits = BCH(v, G18, 12, 0);
      for (i = 0; i < 18; i++) {
        var bit = ((vbits >> i) & 1) === 1;
        setFn(Math.floor(i / 3), size - 11 + (i % 3), bit);
        setFn(size - 11 + (i % 3), Math.floor(i / 3), bit);
      }
    }

    function maskOn(m, r, c) {
      switch (m) {
        case 0: return (r + c) % 2 === 0;
        case 1: return r % 2 === 0;
        case 2: return c % 3 === 0;
        case 3: return (r + c) % 3 === 0;
        case 4: return (Math.floor(r / 2) + Math.floor(c / 3)) % 2 === 0;
        case 5: return (r * c) % 2 + (r * c) % 3 === 0;
        case 6: return ((r * c) % 2 + (r * c) % 3) % 2 === 0;
        default: return ((r * c) % 3 + (r + c) % 2) % 2 === 0;
      }
    }

    function place(mask) {
      var grid = mods.map(function (row) { return row.slice(); });
      var inc = -1, row = size - 1, bitIndex = 7, byteIndex = 0;
      for (var col = size - 1; col > 0; col -= 2) {
        if (col === 6) col--;
        for (;;) {
          for (var cc = 0; cc < 2; cc++) {
            var c2 = col - cc;
            if (!reserved[row][c2]) {
              var dark = false;
              if (byteIndex < out.length) dark = ((out[byteIndex] >>> bitIndex) & 1) === 1;
              if (maskOn(mask, row, c2)) dark = !dark;
              grid[row][c2] = dark;
              bitIndex--;
              if (bitIndex === -1) { byteIndex++; bitIndex = 7; }
            }
          }
          row += inc;
          if (row < 0 || row >= size) { row -= inc; inc = -inc; break; }
        }
      }
      /* format info */
      var fmt = BCH((ECC_BITS[ecc] << 3) | mask, G15, 10, G15_MASK);
      for (var i2 = 0; i2 < 15; i2++) {
        var m = ((fmt >> i2) & 1) === 1;
        if (i2 < 6) grid[i2][8] = m;
        else if (i2 < 8) grid[i2 + 1][8] = m;
        else grid[size - 15 + i2][8] = m;
        if (i2 < 8) grid[8][size - i2 - 1] = m;
        else if (i2 < 9) grid[8][15 - i2 - 1 + 1] = m;
        else grid[8][15 - i2 - 1] = m;
      }
      grid[size - 8][8] = true;
      return grid;
    }

    function penalty(g) {
      var score = 0, r, c, run, dark;
      for (r = 0; r < size; r++) {
        run = 1; dark = g[r][0];
        for (c = 1; c < size; c++) {
          if (g[r][c] === dark) { run++; if (run === 5) score += 3; else if (run > 5) score += 1; }
          else { dark = g[r][c]; run = 1; }
        }
      }
      for (c = 0; c < size; c++) {
        run = 1; dark = g[0][c];
        for (r = 1; r < size; r++) {
          if (g[r][c] === dark) { run++; if (run === 5) score += 3; else if (run > 5) score += 1; }
          else { dark = g[r][c]; run = 1; }
        }
      }
      for (r = 0; r < size - 1; r++) for (c = 0; c < size - 1; c++) {
        var v0 = g[r][c];
        if (v0 === g[r][c + 1] && v0 === g[r + 1][c] && v0 === g[r + 1][c + 1]) score += 3;
      }
      var pat1 = [true, false, true, true, true, false, true, false, false, false, false];
      var pat2 = [false, false, false, false, true, false, true, true, true, false, true];
      function match(get, i0) {
        var ok1 = true, ok2 = true;
        for (var k = 0; k < 11; k++) {
          var vv = get(i0 + k);
          if (vv !== pat1[k]) ok1 = false;
          if (vv !== pat2[k]) ok2 = false;
        }
        return (ok1 ? 40 : 0) + (ok2 ? 40 : 0);
      }
      for (r = 0; r < size; r++) for (c = 0; c <= size - 11; c++) score += match(function (k) { return g[r][k]; }, c);
      for (c = 0; c < size; c++) for (r = 0; r <= size - 11; r++) score += match(function (k) { return g[k][c]; }, r);
      var dk = 0;
      for (r = 0; r < size; r++) for (c = 0; c < size; c++) if (g[r][c]) dk++;
      var ratio = Math.abs(dk * 100 / (size * size) - 50) / 5;
      score += Math.floor(ratio) * 10;
      return score;
    }

    var best = null, bestMask = forceMask;
    if (forceMask === null || forceMask === undefined) {
      for (var mm = 0; mm < 8; mm++) {
        var cand = place(mm), pn = penalty(cand);
        if (!best || pn < best.pn) { best = { grid: cand, pn: pn, mask: mm }; }
      }
      bestMask = best.mask;
    } else {
      best = { grid: place(forceMask), pn: 0, mask: forceMask };
    }
    return { version: v, mask: bestMask, size: size, modules: best.grid, codewords: out };
  }

  var API = { encode: build, RS: RS, dataCodewords: dataCodewords };
  if (typeof module !== 'undefined' && module.exports) module.exports = API;
  else root.MiniQR = API;
  if (root && root !== undefined) root.MiniQR = API;
})(typeof window !== 'undefined' ? window : (typeof globalThis !== 'undefined' ? globalThis : this));
