# Proofs of LAWS.bend, from the proofs in proof/ (layers listed in each
# file's header) over the libraries' code and proofs in ../bend2-libs.
# proof/tgz.bend is the model's tgz round trip from gralha-gzip-frame's
# gzip law; it is checked here too.
import Base
import ./LAWS.bend as Laws
import ./proof/law.bend as Law
import ./proof/sf.bend as Sf
import ./proof/xb.bend as Xb
import ./proof/dd.bend as Dd
import ./proof/clil.bend as Cl
import ./proof/tgz.bend as Tgz

# The real tar law: proof/law.bend. Passing tar c's check (create_ok)
# gives every fact the round trip needs (ck.bend: BR, the check is
# create_ok; DG, NM, NL, SMG, AF). Plain, run_create writes the world's
# archive (PLAIN: the manifest, then each batch's fill and append) and
# run_extract walks it back (XPW). Gzip'd, run_create writes GR.gz_stream of
# its batches (GZC) and run_extract decodes and walks it (GXW). A run that
# fails the check dies at any fuel (dd.bend's DIED); one that passes wrote
# something (NE), so it did not die (KN). lg.bend: passing the check
# bounds the archive by 1 GiB (LARGE).
def Laws.tar_real(world, gz, level, threads, ok, alive):
  Law.SOUND(False{}, False{}, "out", {==}, gz, world, level, threads, ok, alive)

def Laws.tar_dies(world, gz, level, threads, ok):
  Law.COMP(False{}, "out", {==}, gz, world, level, threads, ok)

def Laws.tar_check(world, gz, level, threads, bad):
  Law.CHECK(False{}, "out", {==}, world, gz, level, threads, bad)

def Laws.tar_dead_empty(world, names, gz, level, threads, dead):
  Dd.EMPTY(False{}, "out", {==}, world, names, gz, level, threads, dead)

# The command line: proof/cli.bend parses the args (PC, PX) and starts
# the runs they ask for (CS, XS); clil.bend: the create run is tar_real's,
# verbose or not, into F, and the extract run reads F back from the world
# (both runs generalized over verbose: a verbose name or member costs one
# more turn, cm.bend's MAN and wk1.bend's WALKR.T).
def Laws.tar_cli(z, cv, k, xv, world, threads, f, ok, dash, out, alive):
  Cl.CLI(z, cv, k, xv, world, threads, f, ok, dash, out, alive)

# Safe extraction: proof/sf.bend. Each request of the walk spends a
# unit of its fuel (below 2^32), a stopped run stays put, and a file is put
# only under a cleaned name that passed Tar.unsafe.
def Laws.tar_total(bytes, gz):
  Sf.TOTAL(bytes, gz)

def Laws.tar_safe(bytes, gz):
  Sf.SAFE(bytes, gz)

# The checks on bad input: proof/xb.bend. Bad gzip input dies before
# the walk (fast's CRC is pure's on any array: crcf's FAST, from the
# slicing table checked entry by entry, crct); a bad header dies there.
def Laws.tar_gz_bad(bytes, gz, out, v, isb, okz, ok, gin):
  Xb.GZBAD(bytes, gz, out, v, isb, okz, ok, gin)

def Laws.tar_bad_header(fuel, f, a, name, size, off, n, extract, verbose, files):
  Xb.BADH(fuel, f, a, name, size, off, n, extract, verbose, files)
