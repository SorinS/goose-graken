/* Graken's own file (Apache License 2.0; see NOTICE).
 *
 * The SVE and SVE2 instructions of the silicon check, which only a processor with SVE runs (no
 * Apple processor has it), one per line as in forms.h: F(family, feature, text) for an
 * instruction the model has, X(family, feature, text) for one it is not expected to have, whose
 * check is that the model fails closed while the processor runs it. A feature that starts with
 * "sve" makes the form an SVE form: native.c runs it at a vector length of 128 bits, with the
 * predicate registers p0-p7 and FFR among its inputs and outputs, z0-z7 being v0-v7. Operands are
 * only z0-z7 (v0-v7), p0-p7 and x0-x7 (w0-w7); p7 and FFR hold only monotonic predicates. */
