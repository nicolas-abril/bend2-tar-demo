# The file BendHub publishes: the tool's proofs (PROOF.bend, which imports
# the pure core, the world model and LAWS.bend) and its IO driver
# (tar.bend), so the package carries all of them. Check the laws with
# `bend PROOF.bend`; build the tool with `bend tar.bend -o tar`.
import Base
import ./PROOF.bend as Proof
import ./tar.bend as Driver
