BEND ?= bend
BINARY ?= tar
TWIN ?= tar-c
LIBS ?= ../bend2-libs
LIB_SRC = $(wildcard $(LIBS)/byte-words/*.bend $(LIBS)/byte-words/effs/* $(LIBS)/crc32/*.bend $(LIBS)/deflate/deflate.bend $(LIBS)/gzip-frame/gzip.bend $(LIBS)/gzip-frame/reader.bend $(LIBS)/deflate/window.bend $(LIBS)/ustar/*.bend)

all: $(BINARY)

$(BINARY): tar.bend core.bend $(LIB_SRC)
	$(BEND) tar.bend -o $(BINARY)

$(TWIN): tar.c
	cc -O2 tar.c -o $(TWIN)

check:
	$(BEND) tar.bend

proofs:
	$(BEND) PROOF.bend

smoke: $(BINARY) $(TWIN)
	rm -rf smoke && mkdir smoke && printf 'hello tar\n' > smoke/a.txt && head -c 5000 /dev/urandom > smoke/b.bin
	cd smoke && TAR_ARGS="-cf out.tar a.txt b.bin" ../$(BINARY) && ../$(TWIN) -cf twin.tar a.txt b.bin && cmp out.tar twin.tar
	cd smoke && ../$(BINARY) -czf out.tgz a.txt b.bin && ../$(TWIN) -czf twin.tgz a.txt b.bin && cmp out.tgz twin.tgz
	cd smoke && TAR_ARGS="-czf - a.txt b.bin" ../$(BINARY) > stream.tgz && cmp stream.tgz twin.tgz
	cd smoke && ../$(BINARY) -tzf out.tgz
	cd smoke && mkdir x && cd x && TAR_ARGS="-xzf ../out.tgz" ../../$(BINARY) && cmp a.txt ../a.txt && cmp b.bin ../b.bin
	rm -rf smoke

integrity: $(BINARY)
	sh tests/integrity.sh

clean:
	$(RM) $(BINARY) $(TWIN)
	rm -rf smoke

.PHONY: all check proofs smoke integrity clean
