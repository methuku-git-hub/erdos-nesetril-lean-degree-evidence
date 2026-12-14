module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14592
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P023
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P047
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P065
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14592

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12332 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-475889) 33554432, degreeTerms% "12332 1;12334 -1;21703 -1;25154 -1;25184 -2;32120 -4;23521 -2;32197 -4;38181 -4;43742 -1;43766 -2;43853 -2;43907 -4;34792 -1;38482 -2;44860 -1;44892 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12334 B14592.0;21703 B14592.1;23521 B14592.2;25154 B14592.3;32120 B14592.4;25184 B14592.5;32197 B14592.6;32120 B14592.7;38181 B14592.8;25184 B14592.9;32197 B14592.10;32120 B14592.11;38181 B14592.12;34792 B14592.13;38482 B14592.14;43766 B14592.15;43907 B14592.16;23521 B14592.17;43742 B14592.18;32120 B14592.19;43766 B14592.20;32197 B14592.21;43853 B14592.22;38181 B14592.23;43907 B14592.24;32197 B14592.25;43853 B14592.26;38181 B14592.27;43907 B14592.28;38482 B14592.29;44860 B14592.30;43907 B14592.31;44892 B14592.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12332 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-164133) 67108864, degreeTerms% "12332 1;12333 -1;22062 -1;25184 -1;28267 -2;32197 -4;23521 -1;32120 -1;38181 -2;32037 -1;34792 -1;38247 -3;38482 -3;43742 -1;43766 -1;43853 -3;43907 -3;44822 -1;44860 -2;44892 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12333 B14592.33;22062 B14592.34;23521 B14592.2;25184 B14592.35;32120 B14592.4;28267 B14592.36;32197 B14592.6;32197 B14592.37;38181 B14592.8;28267 B14592.38;32197 B14592.10;32197 B14592.39;38181 B14592.12;38247 B14592.40;38482 B14592.14;43853 B14592.41;43907 B14592.16;32037 B14592.42;43742 B14592.18;34792 B14592.43;43766 B14592.20;38247 B14592.44;43853 B14592.22;38482 B14592.45;43907 B14592.24;38247 B14592.46;43853 B14592.26;38482 B14592.47;43907 B14592.28;44822 B14592.48;44860 B14592.30;44860 B14592.49;44892 B14592.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-164133) 67108864, degreeTerms% "12332 1;12333 -1;22062 -1;25184 -1;28267 -2;32197 -4;23521 -1;32120 -1;38181 -2;32037 -1;34792 -1;38247 -3;38482 -3;43742 -1;43766 -1;43853 -3;43907 -3;44822 -1;44860 -2;44892 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12332 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-164133) 67108864, degreeTerms% "12332 1;12333 -1;22062 -1;23521 -1;32037 -1;43742 -1;25184 -1;32120 -1;34792 -1;43766 -1;28267 -2;32197 -4;38247 -3;43853 -3;38181 -2;38482 -3;43907 -3;44822 -1;44860 -2;44892 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12333 B14592.33;22062 B14592.34;23521 B14592.2;25184 B14592.35;32120 B14592.4;28267 B14592.36;32197 B14592.6;32197 B14592.37;38181 B14592.8;28267 B14592.38;32197 B14592.10;32197 B14592.39;38181 B14592.12;38247 B14592.40;38482 B14592.14;43853 B14592.41;43907 B14592.16;32037 B14592.42;43742 B14592.18;34792 B14592.43;43766 B14592.20;38247 B14592.44;43853 B14592.22;38482 B14592.45;43907 B14592.24;38247 B14592.46;43853 B14592.26;38482 B14592.47;43907 B14592.28;44822 B14592.48;44860 B14592.30;44860 B14592.49;44892 B14592.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12335 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-859777) 33554432, degreeTerms% "12335 1;12340 -1;21708 -1;23547 -1;25201 -2;32265 -2;32580 -1;38182 -1;25238 -1;32370 -1;34806 -2;38532 -2;43776 -1;43972 -1;23560 -1;43828 -1;32303 -2;43912 -2;38209 -1;44172 -1;32396 -1;44831 -1;38574 -2;44933 -2;44002 -1;45046 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12340 B14592.50;21708 B14592.51;23547 B14592.52;25201 B14592.53;32265 B14592.54;25201 B14592.55;32265 B14592.56;32580 B14592.57;38182 B14592.58;25238 B14592.59;32370 B14592.60;34806 B14592.61;38532 B14592.62;34806 B14592.63;38532 B14592.64;43776 B14592.65;43972 B14592.66;23560 B14592.67;43828 B14592.68;32303 B14592.69;43912 B14592.70;32303 B14592.71;43912 B14592.72;38209 B14592.73;44172 B14592.74;32396 B14592.75;44831 B14592.76;38574 B14592.77;44933 B14592.78;38574 B14592.79;44933 B14592.80;44002 B14592.81;45046 B14592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12335 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-679655) 33554432, degreeTerms% "12335 1;12339 -1;22678 -1;23547 -1;28346 -2;32265 -2;33151 -1;38182 -1;31310 -1;32370 -1;38287 -2;38532 -2;43921 -1;43972 -1;38137 -1;43828 -1;38488 -2;43912 -2;40361 -1;44172 -1;44804 -1;44831 -1;44893 -2;44933 -2;44992 -1;45046 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12339 B14592.50;22678 B14592.83;23547 B14592.52;28346 B14592.84;32265 B14592.54;28346 B14592.85;32265 B14592.56;33151 B14592.86;38182 B14592.58;31310 B14592.87;32370 B14592.60;38287 B14592.88;38532 B14592.62;38287 B14592.89;38532 B14592.64;43921 B14592.90;43972 B14592.66;38137 B14592.91;43828 B14592.68;38488 B14592.92;43912 B14592.70;38488 B14592.93;43912 B14592.72;40361 B14592.94;44172 B14592.74;44804 B14592.95;44831 B14592.76;44893 B14592.96;44933 B14592.78;44893 B14592.97;44933 B14592.80;44992 B14592.98;45046 B14592.82"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12335 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2023635) 67108864, degreeTerms% "12335 1;12338 -1;22141 -1;25201 -1;28346 -1;32265 -1;23644 -1;32580 -1;33151 -1;38182 -1;32121 -1;34806 -1;38287 -1;38532 -1;43749 -1;43776 -1;43921 -1;43972 -1;28366 -1;32303 -1;38488 -1;43912 -1;33160 -1;38209 -1;40361 -1;44172 -1;38317 -1;38574 -1;44893 -1;44933 -1;43941 -1;44002 -1;44992 -1;45046 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12338 B14592.99;22141 B14592.100;25201 B14592.53;28346 B14592.84;32265 B14592.54;23644 B14592.101;32580 B14592.57;33151 B14592.86;38182 B14592.58;32121 B14592.102;34806 B14592.61;38287 B14592.88;38532 B14592.62;43749 B14592.103;43776 B14592.65;43921 B14592.90;43972 B14592.66;28366 B14592.104;32303 B14592.69;38488 B14592.92;43912 B14592.70;33160 B14592.105;38209 B14592.73;40361 B14592.94;44172 B14592.74;38317 B14592.106;38574 B14592.77;44893 B14592.96;44933 B14592.78;43941 B14592.107;44002 B14592.81;44992 B14592.98;45046 B14592.82"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2023635) 67108864, degreeTerms% "12335 1;12338 -1;22141 -1;25201 -1;28346 -1;32265 -1;23644 -1;32580 -1;33151 -1;38182 -1;32121 -1;34806 -1;38287 -1;38532 -1;43749 -1;43776 -1;43921 -1;43972 -1;28366 -1;32303 -1;38488 -1;43912 -1;33160 -1;38209 -1;40361 -1;44172 -1;38317 -1;38574 -1;44893 -1;44933 -1;43941 -1;44002 -1;44992 -1;45046 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12335 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-567733) 33554432, degreeTerms% "12335 1;12337 -1;24281 -1;25238 -1;31310 -1;32370 -1;32121 -2;34806 -2;38287 -2;38532 -2;43749 -1;43776 -1;43921 -1;43972 -1;31338 -1;32396 -1;44804 -1;44831 -1;38317 -2;38574 -2;44893 -2;44933 -2;43941 -1;44002 -1;44992 -1;45046 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12337 B14592.50;24281 B14592.108;25238 B14592.59;31310 B14592.87;32370 B14592.60;32121 B14592.102;34806 B14592.61;38287 B14592.88;38532 B14592.62;32121 B14592.109;34806 B14592.63;38287 B14592.89;38532 B14592.64;43749 B14592.103;43776 B14592.65;43921 B14592.90;43972 B14592.66;31338 B14592.110;32396 B14592.75;44804 B14592.95;44831 B14592.76;38317 B14592.106;38574 B14592.77;44893 B14592.96;44933 B14592.78;38317 B14592.111;38574 B14592.79;44893 B14592.97;44933 B14592.80;43941 B14592.107;44002 B14592.81;44992 B14592.98;45046 B14592.82"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12335 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-329543) 16777216, degreeTerms% "12335 1;12336 -1;22702 -1;23560 -1;38137 -1;43828 -1;28366 -2;32303 -2;38488 -2;43912 -2;33160 -1;38209 -1;40361 -1;44172 -1;31338 -1;32396 -1;44804 -1;44831 -1;38317 -2;38574 -2;44893 -2;44933 -2;43941 -1;44002 -1;44992 -1;45046 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12336 B14592.50;22702 B14592.112;23560 B14592.67;38137 B14592.91;43828 B14592.68;28366 B14592.104;32303 B14592.69;38488 B14592.92;43912 B14592.70;28366 B14592.113;32303 B14592.71;38488 B14592.93;43912 B14592.72;33160 B14592.105;38209 B14592.73;40361 B14592.94;44172 B14592.74;31338 B14592.110;32396 B14592.75;44804 B14592.95;44831 B14592.76;38317 B14592.106;38574 B14592.77;44893 B14592.96;44933 B14592.78;38317 B14592.111;38574 B14592.79;44893 B14592.97;44933 B14592.80;43941 B14592.107;44002 B14592.81;44992 B14592.98;45046 B14592.82"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12341 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-518853) 33554432, degreeTerms% "12341 1;12347 -1;21709 -1;23548 -1;25193 -1;32266 -1;25202 -1;32267 -1;32565 -1;38183 -1;25239 -1;32371 -1;34800 -1;38533 -1;34808 -1;38535 -1;43777 -1;43974 -1;23555 -1;43822 -1;32279 -1;43879 -1;32288 -1;43900 -1;38194 -1;44161 -1;32382 -1;44832 -1;38547 -1;44934 -1;38566 -1;44935 -1;43993 -1;45047 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12347 B14592.50;21709 B14592.51;23548 B14592.52;25193 B14592.53;32266 B14592.54;25202 B14592.55;32267 B14592.56;32565 B14592.57;38183 B14592.58;25239 B14592.59;32371 B14592.60;34800 B14592.61;38533 B14592.62;34808 B14592.63;38535 B14592.64;43777 B14592.65;43974 B14592.66;23555 B14592.67;43822 B14592.68;32279 B14592.69;43879 B14592.70;32288 B14592.71;43900 B14592.72;38194 B14592.73;44161 B14592.74;32382 B14592.75;44832 B14592.76;38547 B14592.77;44934 B14592.78;38566 B14592.79;44935 B14592.80;43993 B14592.81;45047 B14592.82"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12341 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-518829) 67108864, degreeTerms% "12341 1;12346 -1;22681 -1;23548 -1;28325 -1;32266 -1;28349 -1;32267 -1;33133 -1;38183 -1;31313 -1;32371 -1;38288 -1;38533 -1;38289 -1;38535 -1;43922 -1;43974 -1;38141 -1;43822 -1;38461 -1;43879 -1;38479 -1;43900 -1;40353 -1;44161 -1;44805 -1;44832 -1;44894 -1;44934 -1;44895 -1;44935 -1;44993 -1;45047 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12346 B14592.50;22681 B14592.83;23548 B14592.52;28325 B14592.84;32266 B14592.54;28349 B14592.85;32267 B14592.56;33133 B14592.86;38183 B14592.58;31313 B14592.87;32371 B14592.60;38288 B14592.88;38533 B14592.62;38289 B14592.89;38535 B14592.64;43922 B14592.90;43974 B14592.66;38141 B14592.114;43822 B14592.68;38461 B14592.92;43879 B14592.70;38479 B14592.93;43900 B14592.72;40353 B14592.94;44161 B14592.74;44805 B14592.115;44832 B14592.76;44894 B14592.96;44934 B14592.78;44895 B14592.97;44935 B14592.80;44993 B14592.98;45047 B14592.82"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12341 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-514241) 33554432, degreeTerms% "12341 1;12345 -1;22121 -1;25193 -1;28325 -1;32266 -1;23636 -1;32565 -1;33133 -1;38183 -1;32096 -1;34800 -1;38288 -1;38533 -1;43750 -1;43777 -1;43922 -1;43974 -1;28330 -1;32279 -1;38461 -1;43879 -1;33136 -1;38194 -1;40353 -1;44161 -1;38300 -1;38547 -1;44894 -1;44934 -1;43932 -1;43993 -1;44993 -1;45047 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12345 B14592.50;22121 B14592.100;25193 B14592.53;28325 B14592.84;32266 B14592.54;23636 B14592.101;32565 B14592.57;33133 B14592.86;38183 B14592.58;32096 B14592.102;34800 B14592.61;38288 B14592.88;38533 B14592.62;43750 B14592.103;43777 B14592.65;43922 B14592.90;43974 B14592.66;28330 B14592.104;32279 B14592.69;38461 B14592.92;43879 B14592.70;33136 B14592.105;38194 B14592.73;40353 B14592.94;44161 B14592.74;38300 B14592.106;38547 B14592.77;44894 B14592.96;44934 B14592.78;43932 B14592.107;43993 B14592.81;44993 B14592.98;45047 B14592.82"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12341 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-106549) 4194304, degreeTerms% "12341 1;12344 -1;22136 -1;25202 -1;28349 -1;32267 -1;23636 -1;32565 -1;33133 -1;38183 -1;32123 -1;34808 -1;38289 -1;38535 -1;43750 -1;43777 -1;43922 -1;43974 -1;28363 -1;32288 -1;38479 -1;43900 -1;33136 -1;38194 -1;40353 -1;44161 -1;38309 -1;38566 -1;44895 -1;44935 -1;43932 -1;43993 -1;44993 -1;45047 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12344 B14592.50;22136 B14592.116;25202 B14592.55;28349 B14592.85;32267 B14592.56;23636 B14592.101;32565 B14592.57;33133 B14592.86;38183 B14592.58;32123 B14592.109;34808 B14592.63;38289 B14592.89;38535 B14592.64;43750 B14592.103;43777 B14592.65;43922 B14592.90;43974 B14592.66;28363 B14592.113;32288 B14592.71;38479 B14592.93;43900 B14592.72;33136 B14592.105;38194 B14592.73;40353 B14592.94;44161 B14592.74;38309 B14592.111;38566 B14592.79;44895 B14592.97;44935 B14592.80;43932 B14592.107;43993 B14592.81;44993 B14592.98;45047 B14592.82"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12341 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1057917) 67108864, degreeTerms% "12341 1;12343 -1;24282 -1;25239 -1;31313 -1;32371 -1;32096 -1;34800 -1;38288 -1;38533 -1;32123 -1;34808 -1;38289 -1;38535 -1;43750 -1;43777 -1;43922 -1;43974 -1;31333 -1;32382 -1;44805 -1;44832 -1;38300 -1;38547 -1;44894 -1;44934 -1;38309 -1;38566 -1;44895 -1;44935 -1;43932 -1;43993 -1;44993 -1;45047 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12343 B14592.50;24282 B14592.108;25239 B14592.59;31313 B14592.87;32371 B14592.60;32096 B14592.102;34800 B14592.61;38288 B14592.88;38533 B14592.62;32123 B14592.109;34808 B14592.63;38289 B14592.89;38535 B14592.64;43750 B14592.103;43777 B14592.65;43922 B14592.90;43974 B14592.66;31333 B14592.110;32382 B14592.75;44805 B14592.115;44832 B14592.76;38300 B14592.106;38547 B14592.77;44894 B14592.96;44934 B14592.78;38309 B14592.111;38566 B14592.79;44895 B14592.97;44935 B14592.80;43932 B14592.107;43993 B14592.81;44993 B14592.98;45047 B14592.82"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12341 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-16215) 67108864, degreeTerms% "12341 1;12342 -1;22698 -1;23555 -1;38141 -1;43822 -1;28330 -1;32279 -1;38461 -1;43879 -1;28363 -1;32288 -1;38479 -1;43900 -1;33136 -1;38194 -1;40353 -1;44161 -1;31333 -1;32382 -1;44805 -1;44832 -1;38300 -1;38547 -1;44894 -1;44934 -1;38309 -1;38566 -1;44895 -1;44935 -1;43932 -1;43993 -1;44993 -1;45047 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12342 B14592.50;22698 B14592.112;23555 B14592.67;38141 B14592.114;43822 B14592.68;28330 B14592.104;32279 B14592.69;38461 B14592.92;43879 B14592.70;28363 B14592.113;32288 B14592.71;38479 B14592.93;43900 B14592.72;33136 B14592.105;38194 B14592.73;40353 B14592.94;44161 B14592.74;31333 B14592.110;32382 B14592.75;44805 B14592.115;44832 B14592.76;38300 B14592.106;38547 B14592.77;44894 B14592.96;44934 B14592.78;38309 B14592.111;38566 B14592.79;44895 B14592.97;44935 B14592.80;43932 B14592.107;43993 B14592.81;44993 B14592.98;45047 B14592.82"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows14592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14608

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12348 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1562741) 67108864, degreeTerms% "12348 1;12352 -1;21710 -1;23549 -2;25203 -2;32269 -4;32581 -1;38185 -2;25240 -1;32373 -2;34807 -2;38536 -4;43778 -1;43975 -2;43829 -1;43913 -2;44173 -1;44833 -1;44936 -2;45048 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12352 B14592.50;21710 B14592.51;23549 B14592.52;25203 B14592.53;32269 B14592.54;25203 B14592.55;32269 B14592.56;32581 B14592.57;38185 B14592.58;25240 B14592.59;32373 B14592.60;34807 B14592.61;38536 B14592.62;34807 B14592.63;38536 B14592.64;43778 B14592.65;43975 B14592.66;23549 B14592.67;43829 B14592.68;32269 B14592.69;43913 B14592.70;32269 B14592.71;43913 B14592.72;38185 B14592.73;44173 B14592.74;32373 B14592.75;44833 B14592.76;38536 B14592.77;44936 B14592.78;38536 B14592.79;44936 B14592.80;43975 B14592.81;45048 B14592.82"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12348 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-184841) 8388608, degreeTerms% "12348 1;12349 -1;22682 -1;23549 -1;28351 -2;32269 -2;33154 -1;38185 -1;31314 -1;32373 -1;38290 -2;38536 -2;43923 -1;43975 -1;38139 -1;43829 -1;38490 -2;43913 -2;40363 -1;44173 -1;44806 -1;44833 -1;44896 -2;44936 -2;44994 -1;45048 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12349 B14592.117;22682 B14592.83;23549 B14592.52;28351 B14592.84;32269 B14592.54;28351 B14592.85;32269 B14592.56;33154 B14592.86;38185 B14592.58;31314 B14592.87;32373 B14592.60;38290 B14592.88;38536 B14592.62;38290 B14592.89;38536 B14592.64;43923 B14592.90;43975 B14592.66;38139 B14592.91;43829 B14592.68;38490 B14592.92;43913 B14592.70;38490 B14592.93;43913 B14592.72;40363 B14592.94;44173 B14592.74;44806 B14592.95;44833 B14592.76;44896 B14592.96;44936 B14592.78;44896 B14592.97;44936 B14592.80;44994 B14592.98;45048 B14592.82"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12348 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1499549) 67108864, degreeTerms% "12348 1;12351 -1;22142 -1;25203 -1;28351 -2;32269 -2;23645 -1;32581 -1;33154 -2;38185 -2;32122 -1;34807 -1;38290 -2;38536 -2;43751 -1;43778 -1;43923 -2;43975 -2;38490 -1;43913 -1;40363 -1;44173 -1;44896 -1;44936 -1;44994 -1;45048 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12351 B14592.99;22142 B14592.100;25203 B14592.53;28351 B14592.84;32269 B14592.54;23645 B14592.101;32581 B14592.57;33154 B14592.86;38185 B14592.58;32122 B14592.102;34807 B14592.61;38290 B14592.88;38536 B14592.62;43751 B14592.103;43778 B14592.65;43923 B14592.90;43975 B14592.66;28351 B14592.104;32269 B14592.69;38490 B14592.92;43913 B14592.70;33154 B14592.105;38185 B14592.73;40363 B14592.94;44173 B14592.74;38290 B14592.106;38536 B14592.77;44896 B14592.96;44936 B14592.78;43923 B14592.107;43975 B14592.81;44994 B14592.98;45048 B14592.82"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1499549) 67108864, degreeTerms% "12348 1;12351 -1;22142 -1;25203 -1;28351 -2;32269 -2;23645 -1;32581 -1;33154 -2;38185 -2;32122 -1;34807 -1;38290 -2;38536 -2;43751 -1;43778 -1;43923 -2;43975 -2;38490 -1;43913 -1;40363 -1;44173 -1;44896 -1;44936 -1;44994 -1;45048 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12348 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2986825) 33554432, degreeTerms% "12348 1;12350 -1;24283 -1;25240 -1;31314 -2;32373 -2;32122 -2;34807 -2;38290 -4;38536 -4;43751 -1;43778 -1;43923 -2;43975 -2;44806 -1;44833 -1;44896 -2;44936 -2;44994 -1;45048 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12350 B14592.50;24283 B14592.108;25240 B14592.59;31314 B14592.87;32373 B14592.60;32122 B14592.102;34807 B14592.61;38290 B14592.88;38536 B14592.62;32122 B14592.109;34807 B14592.63;38290 B14592.89;38536 B14592.64;43751 B14592.103;43778 B14592.65;43923 B14592.90;43975 B14592.66;31314 B14592.110;32373 B14592.75;44806 B14592.95;44833 B14592.76;38290 B14592.106;38536 B14592.77;44896 B14592.96;44936 B14592.78;38290 B14592.111;38536 B14592.79;44896 B14592.97;44936 B14592.80;43923 B14592.107;43975 B14592.81;44994 B14592.98;45048 B14592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12348 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-184841) 8388608, degreeTerms% "12348 1;12349 -1;22682 -1;23549 -1;38139 -1;43829 -1;28351 -2;32269 -2;38490 -2;43913 -2;33154 -1;38185 -1;40363 -1;44173 -1;31314 -1;32373 -1;44806 -1;44833 -1;38290 -2;38536 -2;44896 -2;44936 -2;43923 -1;43975 -1;44994 -1;45048 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12349 B14592.117;22682 B14592.83;23549 B14592.52;28351 B14592.84;32269 B14592.54;28351 B14592.85;32269 B14592.56;33154 B14592.86;38185 B14592.58;31314 B14592.87;32373 B14592.60;38290 B14592.88;38536 B14592.62;38290 B14592.89;38536 B14592.64;43923 B14592.90;43975 B14592.66;38139 B14592.91;43829 B14592.68;38490 B14592.92;43913 B14592.70;38490 B14592.93;43913 B14592.72;40363 B14592.94;44173 B14592.74;44806 B14592.95;44833 B14592.76;44896 B14592.96;44936 B14592.78;44896 B14592.97;44936 B14592.80;44994 B14592.98;45048 B14592.82"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12353 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-400761) 33554432, degreeTerms% "12353 1;12358 -1;21712 -1;23550 -1;25208 -2;32271 -2;32583 -1;38187 -1;25244 -1;32375 -1;34812 -2;38538 -2;43779 -1;43977 -1;23562 -1;43830 -1;32305 -2;43916 -2;38211 -1;44176 -1;32398 -1;44837 -1;38576 -2;44941 -2;44004 -1;45049 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12358 B14592.50;21712 B14592.51;23550 B14592.52;25208 B14592.53;32271 B14592.54;25208 B14592.55;32271 B14592.56;32583 B14592.57;38187 B14592.58;25244 B14592.59;32375 B14592.60;34812 B14592.61;38538 B14592.62;34812 B14592.63;38538 B14592.64;43779 B14592.65;43977 B14592.66;23562 B14592.67;43830 B14592.68;32305 B14592.69;43916 B14592.70;32305 B14592.71;43916 B14592.72;38211 B14592.73;44176 B14592.74;32398 B14592.75;44837 B14592.76;38576 B14592.77;44941 B14592.78;38576 B14592.79;44941 B14592.80;44004 B14592.81;45049 B14592.82"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12353 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-232239) 67108864, degreeTerms% "12353 1;12357 -1;22679 -1;23550 -1;28347 -2;32271 -2;33152 -1;38187 -1;31312 -1;32375 -1;38292 -2;38538 -2;43925 -1;43977 -1;38132 -1;43830 -1;38486 -2;43916 -2;40360 -1;44176 -1;44810 -1;44837 -1;44901 -2;44941 -2;44995 -1;45049 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12357 B14592.50;22679 B14592.83;23550 B14592.52;28347 B14592.84;32271 B14592.54;28347 B14592.85;32271 B14592.56;33152 B14592.86;38187 B14592.58;31312 B14592.87;32375 B14592.60;38292 B14592.88;38538 B14592.62;38292 B14592.89;38538 B14592.64;43925 B14592.90;43977 B14592.66;38132 B14592.91;43830 B14592.68;38486 B14592.92;43916 B14592.70;38486 B14592.93;43916 B14592.72;40360 B14592.94;44176 B14592.74;44810 B14592.95;44837 B14592.76;44901 B14592.96;44941 B14592.78;44901 B14592.97;44941 B14592.80;44995 B14592.98;45049 B14592.82"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12353 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-481497) 67108864, degreeTerms% "12353 1;12356 -1;22143 -1;25208 -1;28347 -1;32271 -1;23646 -1;32583 -1;33152 -1;38187 -1;32124 -1;34812 -1;38292 -1;38538 -1;43752 -1;43779 -1;43925 -1;43977 -1;28356 -1;32305 -1;38486 -1;43916 -1;33157 -1;38211 -1;40360 -1;44176 -1;38319 -1;38576 -1;44901 -1;44941 -1;43943 -1;44004 -1;44995 -1;45049 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12356 B14592.99;22143 B14592.100;25208 B14592.53;28347 B14592.84;32271 B14592.54;23646 B14592.101;32583 B14592.57;33152 B14592.86;38187 B14592.58;32124 B14592.102;34812 B14592.61;38292 B14592.88;38538 B14592.62;43752 B14592.103;43779 B14592.65;43925 B14592.90;43977 B14592.66;28356 B14592.104;32305 B14592.69;38486 B14592.92;43916 B14592.70;33157 B14592.105;38211 B14592.73;40360 B14592.94;44176 B14592.74;38319 B14592.106;38576 B14592.77;44901 B14592.96;44941 B14592.78;43943 B14592.107;44004 B14592.81;44995 B14592.98;45049 B14592.82"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-481497) 67108864, degreeTerms% "12353 1;12356 -1;22143 -1;25208 -1;28347 -1;32271 -1;23646 -1;32583 -1;33152 -1;38187 -1;32124 -1;34812 -1;38292 -1;38538 -1;43752 -1;43779 -1;43925 -1;43977 -1;28356 -1;32305 -1;38486 -1;43916 -1;33157 -1;38211 -1;40360 -1;44176 -1;38319 -1;38576 -1;44901 -1;44941 -1;43943 -1;44004 -1;44995 -1;45049 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12353 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (175493) 33554432, degreeTerms% "12353 1;12355 -1;24284 -1;25244 -1;31312 -1;32375 -1;32124 -2;34812 -2;38292 -2;38538 -2;43752 -1;43779 -1;43925 -1;43977 -1;31327 -1;32398 -1;44810 -1;44837 -1;38319 -2;38576 -2;44901 -2;44941 -2;43943 -1;44004 -1;44995 -1;45049 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12355 B14592.50;24284 B14592.108;25244 B14592.59;31312 B14592.87;32375 B14592.60;32124 B14592.102;34812 B14592.61;38292 B14592.88;38538 B14592.62;32124 B14592.109;34812 B14592.63;38292 B14592.89;38538 B14592.64;43752 B14592.103;43779 B14592.65;43925 B14592.90;43977 B14592.66;31327 B14592.110;32398 B14592.75;44810 B14592.95;44837 B14592.76;38319 B14592.106;38576 B14592.77;44901 B14592.96;44941 B14592.78;38319 B14592.111;38576 B14592.79;44901 B14592.97;44941 B14592.80;43943 B14592.107;44004 B14592.81;44995 B14592.98;45049 B14592.82"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12353 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-232863) 16777216, degreeTerms% "12353 1;12354 -1;22688 -1;23562 -1;38132 -1;43830 -1;28356 -2;32305 -2;38486 -2;43916 -2;33157 -1;38211 -1;40360 -1;44176 -1;31327 -1;32398 -1;44810 -1;44837 -1;38319 -2;38576 -2;44901 -2;44941 -2;43943 -1;44004 -1;44995 -1;45049 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12354 B14592.50;22688 B14592.112;23562 B14592.67;38132 B14592.91;43830 B14592.68;28356 B14592.104;32305 B14592.69;38486 B14592.92;43916 B14592.70;28356 B14592.113;32305 B14592.71;38486 B14592.93;43916 B14592.72;33157 B14592.105;38211 B14592.73;40360 B14592.94;44176 B14592.74;31327 B14592.110;32398 B14592.75;44810 B14592.95;44837 B14592.76;38319 B14592.106;38576 B14592.77;44901 B14592.96;44941 B14592.78;38319 B14592.111;38576 B14592.79;44901 B14592.97;44941 B14592.80;43943 B14592.107;44004 B14592.81;44995 B14592.98;45049 B14592.82"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12359 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-109845) 8388608, degreeTerms% "12359 1;12364 -1;21713 -1;23551 -1;25205 -2;32272 -2;32556 -1;38188 -1;25245 -1;32378 -1;34810 -2;38541 -2;43780 -1;43980 -1;23564 -1;43816 -1;32306 -2;43870 -2;38212 -1;44152 -1;32401 -1;44839 -1;38579 -2;44943 -2;44007 -1;45050 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12364 B14592.50;21713 B14592.51;23551 B14592.52;25205 B14592.53;32272 B14592.54;25205 B14592.55;32272 B14592.56;32556 B14592.57;38188 B14592.58;25245 B14592.59;32378 B14592.60;34810 B14592.61;38541 B14592.62;34810 B14592.63;38541 B14592.64;43780 B14592.65;43980 B14592.66;23564 B14592.67;43816 B14592.68;32306 B14592.69;43870 B14592.70;32306 B14592.71;43870 B14592.72;38212 B14592.73;44152 B14592.74;32401 B14592.75;44839 B14592.76;38579 B14592.77;44943 B14592.78;38579 B14592.79;44943 B14592.80;44007 B14592.81;45050 B14592.82"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12359 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-348881) 33554432, degreeTerms% "12359 1;12363 -1;22683 -1;23551 -1;28316 -2;32272 -2;33123 -1;38188 -1;31317 -1;32378 -1;38295 -2;38541 -2;43928 -1;43980 -1;38135 -1;43816 -1;38453 -2;43870 -2;40345 -1;44152 -1;44812 -1;44839 -1;44903 -2;44943 -2;44996 -1;45050 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12363 B14592.50;22683 B14592.83;23551 B14592.52;28316 B14592.84;32272 B14592.54;28316 B14592.85;32272 B14592.56;33123 B14592.86;38188 B14592.58;31317 B14592.87;32378 B14592.60;38295 B14592.88;38541 B14592.62;38295 B14592.89;38541 B14592.64;43928 B14592.90;43980 B14592.66;38135 B14592.114;43816 B14592.68;38453 B14592.92;43870 B14592.70;38453 B14592.93;43870 B14592.72;40345 B14592.94;44152 B14592.74;44812 B14592.95;44839 B14592.76;44903 B14592.96;44943 B14592.78;44903 B14592.97;44943 B14592.80;44996 B14592.98;45050 B14592.82"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12359 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-454297) 67108864, degreeTerms% "12359 1;12362 -1;22114 -1;25205 -1;28316 -1;32272 -1;23630 -1;32556 -1;33123 -1;38188 -1;32103 -1;34810 -1;38295 -1;38541 -1;43753 -1;43780 -1;43928 -1;43980 -1;28321 -1;32306 -1;38453 -1;43870 -1;33126 -1;38212 -1;40345 -1;44152 -1;38322 -1;38579 -1;44903 -1;44943 -1;43946 -1;44007 -1;44996 -1;45050 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12362 B14592.99;22114 B14592.100;25205 B14592.53;28316 B14592.84;32272 B14592.54;23630 B14592.101;32556 B14592.57;33123 B14592.86;38188 B14592.58;32103 B14592.102;34810 B14592.61;38295 B14592.88;38541 B14592.62;43753 B14592.103;43780 B14592.65;43928 B14592.90;43980 B14592.66;28321 B14592.104;32306 B14592.69;38453 B14592.92;43870 B14592.70;33126 B14592.105;38212 B14592.73;40345 B14592.94;44152 B14592.74;38322 B14592.106;38579 B14592.77;44903 B14592.96;44943 B14592.78;43946 B14592.107;44007 B14592.81;44996 B14592.98;45050 B14592.82"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-454297) 67108864, degreeTerms% "12359 1;12362 -1;22114 -1;25205 -1;28316 -1;32272 -1;23630 -1;32556 -1;33123 -1;38188 -1;32103 -1;34810 -1;38295 -1;38541 -1;43753 -1;43780 -1;43928 -1;43980 -1;28321 -1;32306 -1;38453 -1;43870 -1;33126 -1;38212 -1;40345 -1;44152 -1;38322 -1;38579 -1;44903 -1;44943 -1;43946 -1;44007 -1;44996 -1;45050 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows14608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12359 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-199133) 8388608, degreeTerms% "12359 1;12361 -1;24285 -1;25245 -1;31317 -1;32378 -1;32103 -2;34810 -2;38295 -2;38541 -2;43753 -1;43780 -1;43928 -1;43980 -1;31341 -1;32401 -1;44812 -1;44839 -1;38322 -2;38579 -2;44903 -2;44943 -2;43946 -1;44007 -1;44996 -1;45050 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12361 B14592.50;24285 B14592.108;25245 B14592.59;31317 B14592.87;32378 B14592.60;32103 B14592.102;34810 B14592.61;38295 B14592.88;38541 B14592.62;32103 B14592.109;34810 B14592.63;38295 B14592.89;38541 B14592.64;43753 B14592.103;43780 B14592.65;43928 B14592.90;43980 B14592.66;31341 B14592.110;32401 B14592.75;44812 B14592.95;44839 B14592.76;38322 B14592.106;38579 B14592.77;44903 B14592.96;44943 B14592.78;38322 B14592.111;38579 B14592.79;44903 B14592.97;44943 B14592.80;43946 B14592.107;44007 B14592.81;44996 B14592.98;45050 B14592.82"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12359 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-256573) 67108864, degreeTerms% "12359 1;12360 -1;22703 -1;23564 -1;38135 -1;43816 -1;28321 -2;32306 -2;38453 -2;43870 -2;33126 -1;38212 -1;40345 -1;44152 -1;31341 -1;32401 -1;44812 -1;44839 -1;38322 -2;38579 -2;44903 -2;44943 -2;43946 -1;44007 -1;44996 -1;45050 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12360 B14592.50;22703 B14592.112;23564 B14592.67;38135 B14592.114;43816 B14592.68;28321 B14592.104;32306 B14592.69;38453 B14592.92;43870 B14592.70;28321 B14592.113;32306 B14592.71;38453 B14592.93;43870 B14592.72;33126 B14592.105;38212 B14592.73;40345 B14592.94;44152 B14592.74;31341 B14592.110;32401 B14592.75;44812 B14592.95;44839 B14592.76;38322 B14592.106;38579 B14592.77;44903 B14592.96;44943 B14592.78;38322 B14592.111;38579 B14592.79;44903 B14592.97;44943 B14592.80;43946 B14592.107;44007 B14592.81;44996 B14592.98;45050 B14592.82"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12365 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1467241) 67108864, degreeTerms% "12365 1;12371 -1;21714 -1;23552 -1;25206 -1;32273 -1;25209 -1;32275 -1;32577 -1;38190 -1;25242 -1;32376 -1;34809 -1;38539 -1;34811 -1;38543 -1;43781 -1;43981 -1;23565 -1;43826 -1;32307 -1;43894 -1;32309 -1;43905 -1;38214 -1;44167 -1;32399 -1;44838 -1;38577 -1;44942 -1;38581 -1;44944 -1;44008 -1;45051 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12371 B14592.50;21714 B14592.51;23552 B14592.52;25206 B14592.53;32273 B14592.54;25209 B14592.55;32275 B14592.56;32577 B14592.57;38190 B14592.58;25242 B14592.59;32376 B14592.60;34809 B14592.61;38539 B14592.62;34811 B14592.63;38543 B14592.64;43781 B14592.65;43981 B14592.66;23565 B14592.67;43826 B14592.68;32307 B14592.69;43894 B14592.70;32309 B14592.71;43905 B14592.72;38214 B14592.73;44167 B14592.74;32399 B14592.75;44838 B14592.76;38577 B14592.77;44942 B14592.78;38581 B14592.79;44944 B14592.80;44008 B14592.81;45051 B14592.82"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12365 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-387423) 16777216, degreeTerms% "12365 1;12370 -1;22684 -1;23552 -1;28333 -1;32273 -1;28350 -1;32275 -1;33147 -1;38190 -1;31315 -1;32376 -1;38293 -1;38539 -1;38297 -1;38543 -1;43929 -1;43981 -1;38142 -1;43826 -1;38474 -1;43894 -1;38483 -1;43905 -1;40358 -1;44167 -1;44811 -1;44838 -1;44902 -1;44942 -1;44904 -1;44944 -1;44997 -1;45051 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12370 B14592.50;22684 B14592.83;23552 B14592.52;28333 B14592.84;32273 B14592.54;28350 B14592.85;32275 B14592.56;33147 B14592.86;38190 B14592.58;31315 B14592.87;32376 B14592.60;38293 B14592.88;38539 B14592.62;38297 B14592.89;38543 B14592.64;43929 B14592.90;43981 B14592.66;38142 B14592.91;43826 B14592.68;38474 B14592.92;43894 B14592.70;38483 B14592.93;43905 B14592.72;40358 B14592.94;44167 B14592.74;44811 B14592.95;44838 B14592.76;44902 B14592.96;44942 B14592.78;44904 B14592.97;44944 B14592.80;44997 B14592.98;45051 B14592.82"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12365 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-883523) 67108864, degreeTerms% "12365 1;12369 -1;22127 -1;25206 -1;28333 -1;32273 -1;23642 -1;32577 -1;33147 -1;38190 -1;32088 -1;34809 -1;38293 -1;38539 -1;43754 -1;43781 -1;43929 -1;43981 -1;28338 -1;32307 -1;38474 -1;43894 -1;33150 -1;38214 -1;40358 -1;44167 -1;38320 -1;38577 -1;44902 -1;44942 -1;43947 -1;44008 -1;44997 -1;45051 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12369 B14592.50;22127 B14592.100;25206 B14592.53;28333 B14592.84;32273 B14592.54;23642 B14592.101;32577 B14592.57;33147 B14592.86;38190 B14592.58;32088 B14592.102;34809 B14592.61;38293 B14592.88;38539 B14592.62;43754 B14592.103;43781 B14592.65;43929 B14592.90;43981 B14592.66;28338 B14592.104;32307 B14592.69;38474 B14592.92;43894 B14592.70;33150 B14592.105;38214 B14592.73;40358 B14592.94;44167 B14592.74;38320 B14592.106;38577 B14592.77;44902 B14592.96;44942 B14592.78;43947 B14592.107;44008 B14592.81;44997 B14592.98;45051 B14592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12365 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-844539) 33554432, degreeTerms% "12365 1;12368 -1;22139 -1;25209 -1;28350 -1;32275 -1;23642 -1;32577 -1;33147 -1;38190 -1;32114 -1;34811 -1;38297 -1;38543 -1;43754 -1;43781 -1;43929 -1;43981 -1;28365 -1;32309 -1;38483 -1;43905 -1;33150 -1;38214 -1;40358 -1;44167 -1;38324 -1;38581 -1;44904 -1;44944 -1;43947 -1;44008 -1;44997 -1;45051 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12368 B14592.50;22139 B14592.116;25209 B14592.55;28350 B14592.85;32275 B14592.56;23642 B14592.101;32577 B14592.57;33147 B14592.86;38190 B14592.58;32114 B14592.109;34811 B14592.63;38297 B14592.89;38543 B14592.64;43754 B14592.103;43781 B14592.65;43929 B14592.90;43981 B14592.66;28365 B14592.113;32309 B14592.71;38483 B14592.93;43905 B14592.72;33150 B14592.105;38214 B14592.73;40358 B14592.94;44167 B14592.74;38324 B14592.111;38581 B14592.79;44904 B14592.97;44944 B14592.80;43947 B14592.107;44008 B14592.81;44997 B14592.98;45051 B14592.82"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12365 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1150009) 67108864, degreeTerms% "12365 1;12367 -1;24271 -1;25242 -1;31315 -1;32376 -1;32088 -1;34809 -1;38293 -1;38539 -1;32114 -1;34811 -1;38297 -1;38543 -1;43754 -1;43781 -1;43929 -1;43981 -1;31339 -1;32399 -1;44811 -1;44838 -1;38320 -1;38577 -1;44902 -1;44942 -1;38324 -1;38581 -1;44904 -1;44944 -1;43947 -1;44008 -1;44997 -1;45051 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12367 B14592.50;24271 B14592.108;25242 B14592.59;31315 B14592.87;32376 B14592.60;32088 B14592.102;34809 B14592.61;38293 B14592.88;38539 B14592.62;32114 B14592.109;34811 B14592.63;38297 B14592.89;38543 B14592.64;43754 B14592.103;43781 B14592.65;43929 B14592.90;43981 B14592.66;31339 B14592.110;32399 B14592.75;44811 B14592.95;44838 B14592.76;38320 B14592.106;38577 B14592.77;44902 B14592.96;44942 B14592.78;38324 B14592.111;38581 B14592.79;44904 B14592.97;44944 B14592.80;43947 B14592.107;44008 B14592.81;44997 B14592.98;45051 B14592.82"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12365 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1036533) 67108864, degreeTerms% "12365 1;12366 -1;22704 -1;23565 -1;38142 -1;43826 -1;28338 -1;32307 -1;38474 -1;43894 -1;28365 -1;32309 -1;38483 -1;43905 -1;33150 -1;38214 -1;40358 -1;44167 -1;31339 -1;32399 -1;44811 -1;44838 -1;38320 -1;38577 -1;44902 -1;44942 -1;38324 -1;38581 -1;44904 -1;44944 -1;43947 -1;44008 -1;44997 -1;45051 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12366 B14592.50;22704 B14592.112;23565 B14592.67;38142 B14592.91;43826 B14592.68;28338 B14592.104;32307 B14592.69;38474 B14592.92;43894 B14592.70;28365 B14592.113;32309 B14592.71;38483 B14592.93;43905 B14592.72;33150 B14592.105;38214 B14592.73;40358 B14592.94;44167 B14592.74;31339 B14592.110;32399 B14592.75;44811 B14592.95;44838 B14592.76;38320 B14592.106;38577 B14592.77;44902 B14592.96;44942 B14592.78;38324 B14592.111;38581 B14592.79;44904 B14592.97;44944 B14592.80;43947 B14592.107;44008 B14592.81;44997 B14592.98;45051 B14592.82"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12372 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-989925) 67108864, degreeTerms% "12372 1;12377 -1;21715 -1;23553 -2;25192 -1;32276 -2;25210 -1;32286 -2;32559 -1;38191 -2;25246 -1;32379 -2;34799 -1;38544 -2;34813 -1;38565 -2;43782 -1;43991 -2;43818 -1;43873 -1;43897 -1;44154 -1;44840 -1;44945 -1;44953 -1;45052 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12377 B14592.50;21715 B14592.51;23553 B14592.52;25192 B14592.53;32276 B14592.54;25210 B14592.55;32286 B14592.56;32559 B14592.57;38191 B14592.58;25246 B14592.59;32379 B14592.60;34799 B14592.61;38544 B14592.62;34813 B14592.63;38565 B14592.64;43782 B14592.65;43991 B14592.66;23553 B14592.67;43818 B14592.68;32276 B14592.69;43873 B14592.70;32286 B14592.71;43897 B14592.72;38191 B14592.73;44154 B14592.74;32379 B14592.75;44840 B14592.76;38544 B14592.77;44945 B14592.78;38565 B14592.79;44953 B14592.80;43991 B14592.81;45052 B14592.82"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12372 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1067095) 67108864, degreeTerms% "12372 1;12373 -1;22696 -1;23553 -1;28322 -1;32276 -1;28361 -1;32286 -1;33127 -1;38191 -1;31331 -1;32379 -1;38298 -1;38544 -1;38308 -1;38565 -1;43930 -1;43991 -1;38137 -1;43818 -1;38455 -1;43873 -1;38476 -1;43897 -1;40346 -1;44154 -1;44804 -1;44840 -1;44905 -1;44945 -1;44913 -1;44953 -1;44998 -1;45052 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12373 B14592.117;22696 B14592.83;23553 B14592.52;28322 B14592.84;32276 B14592.54;28361 B14592.85;32286 B14592.56;33127 B14592.86;38191 B14592.58;31331 B14592.87;32379 B14592.60;38298 B14592.88;38544 B14592.62;38308 B14592.89;38565 B14592.64;43930 B14592.90;43991 B14592.66;38137 B14592.114;43818 B14592.68;38455 B14592.92;43873 B14592.70;38476 B14592.93;43897 B14592.72;40346 B14592.94;44154 B14592.74;44804 B14592.115;44840 B14592.76;44905 B14592.96;44945 B14592.78;44913 B14592.97;44953 B14592.80;44998 B14592.98;45052 B14592.82"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12372 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1014823) 67108864, degreeTerms% "12372 1;12376 -1;22116 -1;25192 -1;28322 -2;32276 -2;23632 -1;32559 -1;33127 -2;38191 -2;32091 -1;34799 -1;38298 -2;38544 -2;43756 -1;43782 -1;43930 -2;43991 -2;38455 -1;43873 -1;40346 -1;44154 -1;44905 -1;44945 -1;44998 -1;45052 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12376 B14592.50;22116 B14592.100;25192 B14592.53;28322 B14592.84;32276 B14592.54;23632 B14592.101;32559 B14592.57;33127 B14592.86;38191 B14592.58;32091 B14592.102;34799 B14592.61;38298 B14592.88;38544 B14592.62;43756 B14592.103;43782 B14592.65;43930 B14592.90;43991 B14592.66;28322 B14592.104;32276 B14592.69;38455 B14592.92;43873 B14592.70;33127 B14592.105;38191 B14592.73;40346 B14592.94;44154 B14592.74;38298 B14592.106;38544 B14592.77;44905 B14592.96;44945 B14592.78;43930 B14592.107;43991 B14592.81;44998 B14592.98;45052 B14592.82"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12372 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-894875) 67108864, degreeTerms% "12372 1;12375 -1;22134 -1;25210 -1;28361 -2;32286 -2;23632 -1;32559 -1;33127 -2;38191 -2;32125 -1;34813 -1;38308 -2;38565 -2;43756 -1;43782 -1;43930 -2;43991 -2;38476 -1;43897 -1;40346 -1;44154 -1;44913 -1;44953 -1;44998 -1;45052 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12375 B14592.50;22134 B14592.116;25210 B14592.55;28361 B14592.85;32286 B14592.56;23632 B14592.101;32559 B14592.57;33127 B14592.86;38191 B14592.58;32125 B14592.109;34813 B14592.63;38308 B14592.89;38565 B14592.64;43756 B14592.103;43782 B14592.65;43930 B14592.90;43991 B14592.66;28361 B14592.113;32286 B14592.71;38476 B14592.93;43897 B14592.72;33127 B14592.105;38191 B14592.73;40346 B14592.94;44154 B14592.74;38308 B14592.111;38565 B14592.79;44913 B14592.97;44953 B14592.80;43930 B14592.107;43991 B14592.81;44998 B14592.98;45052 B14592.82"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12372 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-207913) 8388608, degreeTerms% "12372 1;12374 -1;24286 -1;25246 -1;31331 -2;32379 -2;32091 -1;34799 -1;38298 -2;38544 -2;32125 -1;34813 -1;38308 -2;38565 -2;43756 -1;43782 -1;43930 -2;43991 -2;44804 -1;44840 -1;44905 -1;44945 -1;44913 -1;44953 -1;44998 -1;45052 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12374 B14592.50;24286 B14592.108;25246 B14592.59;31331 B14592.87;32379 B14592.60;32091 B14592.102;34799 B14592.61;38298 B14592.88;38544 B14592.62;32125 B14592.109;34813 B14592.63;38308 B14592.89;38565 B14592.64;43756 B14592.103;43782 B14592.65;43930 B14592.90;43991 B14592.66;31331 B14592.110;32379 B14592.75;44804 B14592.115;44840 B14592.76;38298 B14592.106;38544 B14592.77;44905 B14592.96;44945 B14592.78;38308 B14592.111;38565 B14592.79;44913 B14592.97;44953 B14592.80;43930 B14592.107;43991 B14592.81;44998 B14592.98;45052 B14592.82"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12372 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1067095) 67108864, degreeTerms% "12372 1;12373 -1;22696 -1;23553 -1;38137 -1;43818 -1;28322 -1;32276 -1;38455 -1;43873 -1;28361 -1;32286 -1;38476 -1;43897 -1;33127 -1;38191 -1;40346 -1;44154 -1;31331 -1;32379 -1;44804 -1;44840 -1;38298 -1;38544 -1;44905 -1;44945 -1;38308 -1;38565 -1;44913 -1;44953 -1;43930 -1;43991 -1;44998 -1;45052 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12373 B14592.117;22696 B14592.83;23553 B14592.52;28322 B14592.84;32276 B14592.54;28361 B14592.85;32286 B14592.56;33127 B14592.86;38191 B14592.58;31331 B14592.87;32379 B14592.60;38298 B14592.88;38544 B14592.62;38308 B14592.89;38565 B14592.64;43930 B14592.90;43991 B14592.66;38137 B14592.114;43818 B14592.68;38455 B14592.92;43873 B14592.70;38476 B14592.93;43897 B14592.72;40346 B14592.94;44154 B14592.74;44804 B14592.115;44840 B14592.76;44905 B14592.96;44945 B14592.78;44913 B14592.97;44953 B14592.80;44998 B14592.98;45052 B14592.82"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12378 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2729995) 67108864, degreeTerms% "12378 1;12382 -1;21716 -1;23554 -2;25194 -2;32277 -4;32562 -1;38192 -2;25247 -1;32380 -2;34801 -2;38546 -4;43783 -1;43992 -2;43820 -1;43876 -2;44157 -1;44841 -1;44946 -2;45053 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12382 B14592.50;21716 B14592.51;23554 B14592.52;25194 B14592.53;32277 B14592.54;25194 B14592.55;32277 B14592.56;32562 B14592.57;38192 B14592.58;25247 B14592.59;32380 B14592.60;34801 B14592.61;38546 B14592.62;34801 B14592.63;38546 B14592.64;43783 B14592.65;43992 B14592.66;23554 B14592.67;43820 B14592.68;32277 B14592.69;43876 B14592.70;32277 B14592.71;43876 B14592.72;38192 B14592.73;44157 B14592.74;32380 B14592.75;44841 B14592.76;38546 B14592.77;44946 B14592.78;38546 B14592.79;44946 B14592.80;43992 B14592.81;45053 B14592.82"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12378 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (70755) 33554432, degreeTerms% "12378 1;12379 -1;22697 -1;23554 -1;28328 -2;32277 -2;33130 -1;38192 -1;31332 -1;32380 -1;38299 -2;38546 -2;43931 -1;43992 -1;38139 -1;43820 -1;38458 -2;43876 -2;40349 -1;44157 -1;44806 -1;44841 -1;44906 -2;44946 -2;44999 -1;45053 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12379 B14592.117;22697 B14592.83;23554 B14592.52;28328 B14592.84;32277 B14592.54;28328 B14592.85;32277 B14592.56;33130 B14592.86;38192 B14592.58;31332 B14592.87;32380 B14592.60;38299 B14592.88;38546 B14592.62;38299 B14592.89;38546 B14592.64;43931 B14592.90;43992 B14592.66;38139 B14592.114;43820 B14592.68;38458 B14592.92;43876 B14592.70;38458 B14592.93;43876 B14592.72;40349 B14592.94;44157 B14592.74;44806 B14592.115;44841 B14592.76;44906 B14592.96;44946 B14592.78;44906 B14592.97;44946 B14592.80;44999 B14592.98;45053 B14592.82"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows14624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12378 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-377149) 67108864, degreeTerms% "12378 1;12381 -1;22119 -1;25194 -1;28328 -2;32277 -2;23634 -1;32562 -1;33130 -2;38192 -2;32097 -1;34801 -1;38299 -2;38546 -2;43757 -1;43783 -1;43931 -2;43992 -2;38458 -1;43876 -1;40349 -1;44157 -1;44906 -1;44946 -1;44999 -1;45053 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12381 B14592.99;22119 B14592.100;25194 B14592.53;28328 B14592.84;32277 B14592.54;23634 B14592.101;32562 B14592.57;33130 B14592.86;38192 B14592.58;32097 B14592.102;34801 B14592.61;38299 B14592.88;38546 B14592.62;43757 B14592.103;43783 B14592.65;43931 B14592.90;43992 B14592.66;28328 B14592.104;32277 B14592.69;38458 B14592.92;43876 B14592.70;33130 B14592.105;38192 B14592.73;40349 B14592.94;44157 B14592.74;38299 B14592.106;38546 B14592.77;44906 B14592.96;44946 B14592.78;43931 B14592.107;43992 B14592.81;44999 B14592.98;45053 B14592.82"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-377149) 67108864, degreeTerms% "12378 1;12381 -1;22119 -1;25194 -1;28328 -2;32277 -2;23634 -1;32562 -1;33130 -2;38192 -2;32097 -1;34801 -1;38299 -2;38546 -2;43757 -1;43783 -1;43931 -2;43992 -2;38458 -1;43876 -1;40349 -1;44157 -1;44906 -1;44946 -1;44999 -1;45053 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12378 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1685939) 67108864, degreeTerms% "12378 1;12380 -1;24287 -1;25247 -1;31332 -2;32380 -2;32097 -2;34801 -2;38299 -4;38546 -4;43757 -1;43783 -1;43931 -2;43992 -2;44806 -1;44841 -1;44906 -2;44946 -2;44999 -1;45053 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12380 B14592.50;24287 B14592.108;25247 B14592.59;31332 B14592.87;32380 B14592.60;32097 B14592.102;34801 B14592.61;38299 B14592.88;38546 B14592.62;32097 B14592.109;34801 B14592.63;38299 B14592.89;38546 B14592.64;43757 B14592.103;43783 B14592.65;43931 B14592.90;43992 B14592.66;31332 B14592.110;32380 B14592.75;44806 B14592.115;44841 B14592.76;38299 B14592.106;38546 B14592.77;44906 B14592.96;44946 B14592.78;38299 B14592.111;38546 B14592.79;44906 B14592.97;44946 B14592.80;43931 B14592.107;43992 B14592.81;44999 B14592.98;45053 B14592.82"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12378 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (70755) 33554432, degreeTerms% "12378 1;12379 -1;22697 -1;23554 -1;38139 -1;43820 -1;28328 -2;32277 -2;38458 -2;43876 -2;33130 -1;38192 -1;40349 -1;44157 -1;31332 -1;32380 -1;44806 -1;44841 -1;38299 -2;38546 -2;44906 -2;44946 -2;43931 -1;43992 -1;44999 -1;45053 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12379 B14592.117;22697 B14592.83;23554 B14592.52;28328 B14592.84;32277 B14592.54;28328 B14592.85;32277 B14592.56;33130 B14592.86;38192 B14592.58;31332 B14592.87;32380 B14592.60;38299 B14592.88;38546 B14592.62;38299 B14592.89;38546 B14592.64;43931 B14592.90;43992 B14592.66;38139 B14592.114;43820 B14592.68;38458 B14592.92;43876 B14592.70;38458 B14592.93;43876 B14592.72;40349 B14592.94;44157 B14592.74;44806 B14592.115;44841 B14592.76;44906 B14592.96;44946 B14592.78;44906 B14592.97;44946 B14592.80;44999 B14592.98;45053 B14592.82"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12383 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-536605) 67108864, degreeTerms% "12383 1;12388 -1;21718 -1;23556 -2;25199 -1;32281 -2;25215 -1;32290 -2;32567 -1;38196 -2;25252 -1;32384 -2;34805 -1;38549 -2;34820 -1;38568 -2;43784 -1;43995 -2;43823 -1;43881 -1;43902 -1;44163 -1;44844 -1;44949 -1;44955 -1;45054 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12388 B14592.50;21718 B14592.51;23556 B14592.52;25199 B14592.53;32281 B14592.54;25215 B14592.55;32290 B14592.56;32567 B14592.57;38196 B14592.58;25252 B14592.59;32384 B14592.60;34805 B14592.61;38549 B14592.62;34820 B14592.63;38568 B14592.64;43784 B14592.65;43995 B14592.66;23556 B14592.67;43823 B14592.68;32281 B14592.69;43881 B14592.70;32290 B14592.71;43902 B14592.72;38196 B14592.73;44163 B14592.74;32384 B14592.75;44844 B14592.76;38549 B14592.77;44949 B14592.78;38568 B14592.79;44955 B14592.80;43995 B14592.81;45054 B14592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12383 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1200655) 67108864, degreeTerms% "12383 1;12384 -1;22687 -1;23556 -1;28326 -1;32281 -1;28354 -1;32290 -1;33134 -1;38196 -1;31326 -1;32384 -1;38302 -1;38549 -1;38311 -1;38568 -1;43934 -1;43995 -1;38135 -1;43823 -1;38460 -1;43881 -1;38478 -1;43902 -1;40352 -1;44163 -1;44812 -1;44844 -1;44909 -1;44949 -1;44915 -1;44955 -1;45000 -1;45054 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12384 B14592.117;22687 B14592.83;23556 B14592.52;28326 B14592.84;32281 B14592.54;28354 B14592.85;32290 B14592.56;33134 B14592.86;38196 B14592.58;31326 B14592.87;32384 B14592.60;38302 B14592.88;38549 B14592.62;38311 B14592.89;38568 B14592.64;43934 B14592.90;43995 B14592.66;38135 B14592.91;43823 B14592.68;38460 B14592.92;43881 B14592.70;38478 B14592.93;43902 B14592.72;40352 B14592.94;44163 B14592.74;44812 B14592.115;44844 B14592.76;44909 B14592.96;44949 B14592.78;44915 B14592.97;44955 B14592.80;45000 B14592.98;45054 B14592.82"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12383 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-54525) 4194304, degreeTerms% "12383 1;12387 -1;22122 -1;25199 -1;28326 -2;32281 -2;23637 -1;32567 -1;33134 -2;38196 -2;32098 -1;34805 -1;38302 -2;38549 -2;43758 -1;43784 -1;43934 -2;43995 -2;38460 -1;43881 -1;40352 -1;44163 -1;44909 -1;44949 -1;45000 -1;45054 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12387 B14592.50;22122 B14592.100;25199 B14592.53;28326 B14592.84;32281 B14592.54;23637 B14592.101;32567 B14592.57;33134 B14592.86;38196 B14592.58;32098 B14592.102;34805 B14592.61;38302 B14592.88;38549 B14592.62;43758 B14592.103;43784 B14592.65;43934 B14592.90;43995 B14592.66;28326 B14592.104;32281 B14592.69;38460 B14592.92;43881 B14592.70;33134 B14592.105;38196 B14592.73;40352 B14592.94;44163 B14592.74;38302 B14592.106;38549 B14592.77;44909 B14592.96;44949 B14592.78;43934 B14592.107;43995 B14592.81;45000 B14592.98;45054 B14592.82"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12383 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-749243) 33554432, degreeTerms% "12383 1;12386 -1;22137 -1;25215 -1;28354 -2;32290 -2;23637 -1;32567 -1;33134 -2;38196 -2;32126 -1;34820 -1;38311 -2;38568 -2;43758 -1;43784 -1;43934 -2;43995 -2;38478 -1;43902 -1;40352 -1;44163 -1;44915 -1;44955 -1;45000 -1;45054 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12386 B14592.50;22137 B14592.116;25215 B14592.55;28354 B14592.85;32290 B14592.56;23637 B14592.101;32567 B14592.57;33134 B14592.86;38196 B14592.58;32126 B14592.109;34820 B14592.63;38311 B14592.89;38568 B14592.64;43758 B14592.103;43784 B14592.65;43934 B14592.90;43995 B14592.66;28354 B14592.113;32290 B14592.71;38478 B14592.93;43902 B14592.72;33134 B14592.105;38196 B14592.73;40352 B14592.94;44163 B14592.74;38311 B14592.111;38568 B14592.79;44915 B14592.97;44955 B14592.80;43934 B14592.107;43995 B14592.81;45000 B14592.98;45054 B14592.82"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12383 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-13187) 8388608, degreeTerms% "12383 1;12385 -1;24288 -1;25252 -1;31326 -2;32384 -2;32098 -1;34805 -1;38302 -2;38549 -2;32126 -1;34820 -1;38311 -2;38568 -2;43758 -1;43784 -1;43934 -2;43995 -2;44812 -1;44844 -1;44909 -1;44949 -1;44915 -1;44955 -1;45000 -1;45054 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12385 B14592.50;24288 B14592.108;25252 B14592.59;31326 B14592.87;32384 B14592.60;32098 B14592.102;34805 B14592.61;38302 B14592.88;38549 B14592.62;32126 B14592.109;34820 B14592.63;38311 B14592.89;38568 B14592.64;43758 B14592.103;43784 B14592.65;43934 B14592.90;43995 B14592.66;31326 B14592.110;32384 B14592.75;44812 B14592.115;44844 B14592.76;38302 B14592.106;38549 B14592.77;44909 B14592.96;44949 B14592.78;38311 B14592.111;38568 B14592.79;44915 B14592.97;44955 B14592.80;43934 B14592.107;43995 B14592.81;45000 B14592.98;45054 B14592.82"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12383 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1200655) 67108864, degreeTerms% "12383 1;12384 -1;22687 -1;23556 -1;38135 -1;43823 -1;28326 -1;32281 -1;38460 -1;43881 -1;28354 -1;32290 -1;38478 -1;43902 -1;33134 -1;38196 -1;40352 -1;44163 -1;31326 -1;32384 -1;44812 -1;44844 -1;38302 -1;38549 -1;44909 -1;44949 -1;38311 -1;38568 -1;44915 -1;44955 -1;43934 -1;43995 -1;45000 -1;45054 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12384 B14592.117;22687 B14592.83;23556 B14592.52;28326 B14592.84;32281 B14592.54;28354 B14592.85;32290 B14592.56;33134 B14592.86;38196 B14592.58;31326 B14592.87;32384 B14592.60;38302 B14592.88;38549 B14592.62;38311 B14592.89;38568 B14592.64;43934 B14592.90;43995 B14592.66;38135 B14592.91;43823 B14592.68;38460 B14592.92;43881 B14592.70;38478 B14592.93;43902 B14592.72;40352 B14592.94;44163 B14592.74;44812 B14592.115;44844 B14592.76;44909 B14592.96;44949 B14592.78;44915 B14592.97;44955 B14592.80;45000 B14592.98;45054 B14592.82"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12389 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (7381) 1048576, degreeTerms% "12389 1;12394 -1;21719 -1;23557 -2;25196 -1;32282 -2;25212 -1;32291 -2;32553 -1;38197 -2;25253 -1;32388 -2;34803 -1;38552 -2;34816 -1;38571 -2;43785 -1;43999 -2;43814 -1;43864 -1;43867 -1;44149 -1;44847 -1;44951 -1;44957 -1;45055 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12394 B14592.50;21719 B14592.51;23557 B14592.52;25196 B14592.53;32282 B14592.54;25212 B14592.55;32291 B14592.56;32553 B14592.57;38197 B14592.58;25253 B14592.59;32388 B14592.60;34803 B14592.61;38552 B14592.62;34816 B14592.63;38571 B14592.64;43785 B14592.65;43999 B14592.66;23557 B14592.67;43814 B14592.68;32282 B14592.69;43864 B14592.70;32291 B14592.71;43867 B14592.72;38197 B14592.73;44149 B14592.74;32388 B14592.75;44847 B14592.76;38552 B14592.77;44951 B14592.78;38571 B14592.79;44957 B14592.80;43999 B14592.81;45055 B14592.82"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12389 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-15875) 2097152, degreeTerms% "12389 1;12390 -1;22699 -1;23557 -1;28313 -1;32282 -1;28319 -1;32291 -1;33120 -1;38197 -1;31337 -1;32388 -1;38305 -1;38552 -1;38314 -1;38571 -1;43938 -1;43999 -1;38132 -1;43814 -1;38447 -1;43864 -1;38450 -1;43867 -1;40342 -1;44149 -1;44810 -1;44847 -1;44911 -1;44951 -1;44917 -1;44957 -1;45001 -1;45055 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12390 B14592.117;22699 B14592.83;23557 B14592.52;28313 B14592.84;32282 B14592.54;28319 B14592.85;32291 B14592.56;33120 B14592.86;38197 B14592.58;31337 B14592.87;32388 B14592.60;38305 B14592.88;38552 B14592.62;38314 B14592.89;38571 B14592.64;43938 B14592.90;43999 B14592.66;38132 B14592.114;43814 B14592.68;38447 B14592.92;43864 B14592.70;38450 B14592.93;43867 B14592.72;40342 B14592.94;44149 B14592.74;44810 B14592.115;44847 B14592.76;44911 B14592.96;44951 B14592.78;44917 B14592.97;44957 B14592.80;45001 B14592.98;45055 B14592.82"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12389 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2945) 33554432, degreeTerms% "12389 1;12393 -1;22109 -1;25196 -1;28313 -2;32282 -2;23628 -1;32553 -1;33120 -2;38197 -2;32092 -1;34803 -1;38305 -2;38552 -2;43759 -1;43785 -1;43938 -2;43999 -2;38447 -1;43864 -1;40342 -1;44149 -1;44911 -1;44951 -1;45001 -1;45055 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12393 B14592.50;22109 B14592.100;25196 B14592.53;28313 B14592.84;32282 B14592.54;23628 B14592.101;32553 B14592.57;33120 B14592.86;38197 B14592.58;32092 B14592.102;34803 B14592.61;38305 B14592.88;38552 B14592.62;43759 B14592.103;43785 B14592.65;43938 B14592.90;43999 B14592.66;28313 B14592.104;32282 B14592.69;38447 B14592.92;43864 B14592.70;33120 B14592.105;38197 B14592.73;40342 B14592.94;44149 B14592.74;38305 B14592.106;38552 B14592.77;44911 B14592.96;44951 B14592.78;43938 B14592.107;43999 B14592.81;45001 B14592.98;45055 B14592.82"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12389 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-808199) 67108864, degreeTerms% "12389 1;12392 -1;22112 -1;25212 -1;28319 -2;32291 -2;23628 -1;32553 -1;33120 -2;38197 -2;32104 -1;34816 -1;38314 -2;38571 -2;43759 -1;43785 -1;43938 -2;43999 -2;38450 -1;43867 -1;40342 -1;44149 -1;44917 -1;44957 -1;45001 -1;45055 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12392 B14592.50;22112 B14592.116;25212 B14592.55;28319 B14592.85;32291 B14592.56;23628 B14592.101;32553 B14592.57;33120 B14592.86;38197 B14592.58;32104 B14592.109;34816 B14592.63;38314 B14592.89;38571 B14592.64;43759 B14592.103;43785 B14592.65;43938 B14592.90;43999 B14592.66;28319 B14592.113;32291 B14592.71;38450 B14592.93;43867 B14592.72;33120 B14592.105;38197 B14592.73;40342 B14592.94;44149 B14592.74;38314 B14592.111;38571 B14592.79;44917 B14592.97;44957 B14592.80;43938 B14592.107;43999 B14592.81;45001 B14592.98;45055 B14592.82"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12389 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-338343) 33554432, degreeTerms% "12389 1;12391 -1;24289 -1;25253 -1;31337 -2;32388 -2;32092 -1;34803 -1;38305 -2;38552 -2;32104 -1;34816 -1;38314 -2;38571 -2;43759 -1;43785 -1;43938 -2;43999 -2;44810 -1;44847 -1;44911 -1;44951 -1;44917 -1;44957 -1;45001 -1;45055 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12391 B14592.50;24289 B14592.108;25253 B14592.59;31337 B14592.87;32388 B14592.60;32092 B14592.102;34803 B14592.61;38305 B14592.88;38552 B14592.62;32104 B14592.109;34816 B14592.63;38314 B14592.89;38571 B14592.64;43759 B14592.103;43785 B14592.65;43938 B14592.90;43999 B14592.66;31337 B14592.110;32388 B14592.75;44810 B14592.115;44847 B14592.76;38305 B14592.106;38552 B14592.77;44911 B14592.96;44951 B14592.78;38314 B14592.111;38571 B14592.79;44917 B14592.97;44957 B14592.80;43938 B14592.107;43999 B14592.81;45001 B14592.98;45055 B14592.82"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12389 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-15875) 2097152, degreeTerms% "12389 1;12390 -1;22699 -1;23557 -1;38132 -1;43814 -1;28313 -1;32282 -1;38447 -1;43864 -1;28319 -1;32291 -1;38450 -1;43867 -1;33120 -1;38197 -1;40342 -1;44149 -1;31337 -1;32388 -1;44810 -1;44847 -1;38305 -1;38552 -1;44911 -1;44951 -1;38314 -1;38571 -1;44917 -1;44957 -1;43938 -1;43999 -1;45001 -1;45055 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12390 B14592.117;22699 B14592.83;23557 B14592.52;28313 B14592.84;32282 B14592.54;28319 B14592.85;32291 B14592.56;33120 B14592.86;38197 B14592.58;31337 B14592.87;32388 B14592.60;38305 B14592.88;38552 B14592.62;38314 B14592.89;38571 B14592.64;43938 B14592.90;43999 B14592.66;38132 B14592.114;43814 B14592.68;38447 B14592.92;43864 B14592.70;38450 B14592.93;43867 B14592.72;40342 B14592.94;44149 B14592.74;44810 B14592.115;44847 B14592.76;44911 B14592.96;44951 B14592.78;44917 B14592.97;44957 B14592.80;45001 B14592.98;45055 B14592.82"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows14640
end
