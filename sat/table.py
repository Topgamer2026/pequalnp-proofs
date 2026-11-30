N = 22759609243129570540865671900730193919
print("N =", N)
print("N bits =", N.bit_length())
# truth table little-endian tableIndex: index = sum x_i true * 2^i
bits = [(N >> i) & 1 for i in range(128)]
print("popcount =", sum(bits))
ones = [i for i,b in enumerate(bits) if b]
zeros = [i for i,b in enumerate(bits) if not b]
print("ones count", len(ones), "zeros count", len(zeros))
print("ones:", ones)
print("hex (bit i = f(i)): 0x%032x" % N)
# monotonicity check: if x <= y then f(x)<=f(y)
mono_up = all(not (bits[x] and (y & ~x)==y and not bits[y]) for x in range(128) for y in range(128) if (y & x)==x)
print("monotone increasing:", mono_up)
