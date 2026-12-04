# tar: a bsdtar-style archiver in Bend — create, list and extract ustar
# archives, gzip'd or not, with a DEFLATE encoder (dynamic Huffman over
# LZ77) and decoder from the gralha libraries. The command line is bsdtar's spelling;
# with no arguments, it is read from the TAR_ARGS environment variable:
#
#   bend tar.bend -czvf out.tgz a.txt b.txt
#   ./tar -tzf out.tgz
#   TAR_ARGS="-xvf in.tar" ./tar
#
# Flags: c create, x extract, t list, f FILE (- for stdin/stdout), z gzip,
# v verbose, 0-9 the gzip level (6 by default); bundled with or without
# the leading dash. There is no mkdir or readdir, so an archive holds the
# files named on the command line and directory entries are skipped.
#
# All of tar is the pure step machine of ../bend2-libs/tar/core.bend: this
# file only performs its requests, one effect each, and feeds the answers
# back. Proofs about Tar.step (and Tar.run_create, Tar.run_extract, which
# run it against a pure world) are about the code this binary runs.
import Base
import ../bend2-libs/byte-words/io.bend as WIO
import ../bend2-libs/tar/core.bend as Tar

def go(fuel: Nat, g: Tar.Go) -> IO(Unit):
  match fuel, g:
    case 0n, k:
      IO.die(Unit, 1, "tar: step limit")
    case 1n+p, Tar.Go{q, st}:
      match q:
        case Tar.QArgs{}:
          IO.bind(List<String>, Unit, IO.args(), x => go(p, Tar.step(st, Tar.AArgs{x})))
        case Tar.QEnv{name}:
          IO.bind(Result<&1, &1, U32 & String, String>, Unit, IO.get_env(name), x => go(p, Tar.step(st, Tar.AEnv{x})))
        case Tar.QThreads{}:
          IO.bind(U32, Unit, IO.thread_count(), x => go(p, Tar.step(st, Tar.ANum{x})))
        case Tar.QSize{name}:
          IO.bind(U32, Unit, WIO.file_size(name), x => go(p, Tar.step(st, Tar.ANum{x})))
        case Tar.QRead{name}:
          IO.bind(Array<U32> & U32, Unit, WIO.read(name), x => go(p, Tar.step(st, Tar.AData{x})))
        case Tar.QFill{name, off, a, start, n}:
          IO.bind(Array<U32>, Unit, WIO.fill_at(name, off, a, start, n), x => go(p, Tar.step(st, Tar.AArr{x})))
        case Tar.QPut{name, a, start, n}:
          IO.bind(Array<U32>, Unit, WIO.write(name, a, start, n), x => go(p, Tar.step(st, Tar.AArr{x})))
        case Tar.QAppend{name, a, start, n}:
          IO.bind(Array<U32>, Unit, WIO.append_at(name, a, start, n), x => go(p, Tar.step(st, Tar.AArr{x})))
        case Tar.QSay{line}:
          IO.bind(Unit, Unit, IO.print_err(line), x => go(p, Tar.step(st, Tar.AGo{})))
        case Tar.QPrint{line}:
          IO.bind(Unit, Unit, IO.print(line), x => go(p, Tar.step(st, Tar.AGo{})))
        case Tar.QDie{line}:
          IO.die(Unit, 1, line)
        case Tar.QDone{}:
          IO.pure(Unit, Unit{})

def main() -> IO(Unit):
  go(Tar.fuel(), Tar.boot())
