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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11904
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import ENReplay.Keys.P018
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P042
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P055
public import ENReplay.Keys.P060
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P067
public import ENReplay.Keys.P019
public import ENReplay.Keys.P034
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P044
public import ENReplay.Keys.P047
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P061
public import ENReplay.Keys.P066
public import ENReplay.Keys.P068

@[expose] public section

/- ENReplay.Batches.Degree.B0186 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11904

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09770 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2448545) 67108864, degreeTerms% "09770 1;09772 -1;19021 -1;20214 -1;21093 -1;21175 -1;27471 -1;28675 -1;31384 -1;31525 -1;27760 -1;29703 -2;33309 -2;33533 -2;37100 -1;39137 -2;39293 -2;32131 -1;32352 -1;33327 -1;33554 -1;32335 -1;38513 -1;39151 -1;39307 -1;41131 -1;41162 -2;41485 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09772 B11904.0;19021 B11904.1;20214 B11904.2;21093 B11904.3;21175 B11904.4;27471 B11904.5;28675 B11904.6;31384 B11904.7;31525 B11904.8;27760 B11904.9;29703 B11904.10;33309 B11904.11;33533 B11904.12;29703 B11904.13;37100 B11904.14;39137 B11904.15;39293 B11904.16;32131 B11904.17;32352 B11904.18;33327 B11904.19;33554 B11904.20;32335 B11904.21;38513 B11904.22;39151 B11904.23;39307 B11904.24;33309 B11904.25;39137 B11904.26;41131 B11904.27;41162 B11904.28;33533 B11904.29;39293 B11904.30;41162 B11904.31;41485 B11904.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09770 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4127825) 67108864, degreeTerms% "09770 1;09771 -1;19048 -1;20223 -1;21093 -1;21175 -1;27488 -1;28685 -1;31384 -1;31525 -1;32131 -1;32335 -1;33309 -1;33533 -1;32352 -1;38513 -1;39137 -1;39293 -1;27781 -1;29732 -2;33327 -2;33554 -2;37118 -1;39151 -2;39307 -2;41131 -1;41162 -2;41485 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09771 B11904.0;19048 B11904.33;20223 B11904.34;21093 B11904.3;21175 B11904.4;27488 B11904.35;28685 B11904.36;31384 B11904.7;31525 B11904.8;32131 B11904.37;32335 B11904.38;33309 B11904.11;33533 B11904.12;32352 B11904.39;38513 B11904.40;39137 B11904.15;39293 B11904.16;27781 B11904.41;29732 B11904.42;33327 B11904.19;33554 B11904.20;29732 B11904.43;37118 B11904.44;39151 B11904.23;39307 B11904.24;33327 B11904.45;39151 B11904.46;41131 B11904.27;41162 B11904.28;33554 B11904.47;39307 B11904.48;41162 B11904.31;41485 B11904.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09770 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2469247) 33554432, degreeTerms% "09770 1;09773 -1;18285 -1;24876 -1;27471 -1;28675 -2;27488 -1;28685 -2;31384 -1;31525 -2;20214 -1;29703 -1;37100 -1;32352 -1;38513 -2;39137 -1;39293 -2;20223 -1;32335 -1;29732 -1;37118 -1;39151 -1;39307 -2;21175 -1;33533 -1;33554 -1;41162 -1;41485 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09773 B11904.0;18285 B11904.49;20214 B11904.2;20223 B11904.34;21175 B11904.4;24876 B11904.50;28675 B11904.6;28685 B11904.36;31525 B11904.8;27471 B11904.51;29703 B11904.10;32335 B11904.38;33533 B11904.12;28675 B11904.52;37100 B11904.14;38513 B11904.40;39293 B11904.16;27488 B11904.53;32352 B11904.18;29732 B11904.42;33554 B11904.20;28685 B11904.54;38513 B11904.22;37118 B11904.44;39307 B11904.24;31384 B11904.55;39137 B11904.26;39151 B11904.46;41162 B11904.28;31525 B11904.56;39293 B11904.30;39307 B11904.48;41485 B11904.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09770 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2448545) 67108864, degreeTerms% "09770 1;09772 -1;19021 -1;27471 -1;27760 -1;29703 -2;32131 -1;32335 -1;33309 -2;33533 -2;20214 -1;28675 -1;37100 -1;32352 -1;38513 -1;39137 -2;39293 -2;21093 -1;31384 -1;33327 -1;39151 -1;41131 -1;41162 -2;21175 -1;31525 -1;33554 -1;39307 -1;41485 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09772 B11904.0;19021 B11904.1;20214 B11904.2;21093 B11904.3;21175 B11904.4;27471 B11904.5;28675 B11904.6;31384 B11904.7;31525 B11904.8;27760 B11904.9;29703 B11904.10;33309 B11904.11;33533 B11904.12;29703 B11904.13;37100 B11904.14;39137 B11904.15;39293 B11904.16;32131 B11904.17;32352 B11904.18;33327 B11904.19;33554 B11904.20;32335 B11904.21;38513 B11904.22;39151 B11904.23;39307 B11904.24;33309 B11904.25;39137 B11904.26;41131 B11904.27;41162 B11904.28;33533 B11904.29;39293 B11904.30;41162 B11904.31;41485 B11904.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09770 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4127825) 67108864, degreeTerms% "09770 1;09771 -1;19048 -1;27488 -1;32131 -1;32352 -1;27781 -1;29732 -2;33327 -2;33554 -2;20223 -1;28685 -1;32335 -1;38513 -1;37118 -1;39151 -2;39307 -2;21093 -1;31384 -1;33309 -1;39137 -1;41131 -1;41162 -2;21175 -1;31525 -1;33533 -1;39293 -1;41485 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09771 B11904.0;19048 B11904.33;20223 B11904.34;21093 B11904.3;21175 B11904.4;27488 B11904.35;28685 B11904.36;31384 B11904.7;31525 B11904.8;32131 B11904.37;32335 B11904.38;33309 B11904.11;33533 B11904.12;32352 B11904.39;38513 B11904.40;39137 B11904.15;39293 B11904.16;27781 B11904.41;29732 B11904.42;33327 B11904.19;33554 B11904.20;29732 B11904.43;37118 B11904.44;39151 B11904.23;39307 B11904.24;33327 B11904.45;39151 B11904.46;41131 B11904.27;41162 B11904.28;33554 B11904.47;39307 B11904.48;41162 B11904.31;41485 B11904.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09774 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1802151) 8388608, degreeTerms% "09774 1;09780 -1;18286 -1;20215 -1;20224 -1;21176 -1;24879 -1;28677 -1;28686 -1;31526 -1;27472 -1;29705 -1;32336 -1;33534 -1;28692 -1;37102 -1;38514 -1;39294 -1;27484 -1;32351 -1;29730 -1;33553 -1;28700 -1;38524 -1;37120 -1;39308 -1;31396 -1;39167 -1;39172 -1;41163 -1;31535 -1;39323 -1;39328 -1;41486 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09780 B11904.57;18286 B11904.49;20215 B11904.2;20224 B11904.34;21176 B11904.4;24879 B11904.50;28677 B11904.6;28686 B11904.36;31526 B11904.8;27472 B11904.51;29705 B11904.10;32336 B11904.38;33534 B11904.12;28692 B11904.52;37102 B11904.14;38514 B11904.40;39294 B11904.16;27484 B11904.53;32351 B11904.18;29730 B11904.42;33553 B11904.20;28700 B11904.54;38524 B11904.58;37120 B11904.44;39308 B11904.24;31396 B11904.55;39167 B11904.26;39172 B11904.46;41163 B11904.28;31535 B11904.56;39323 B11904.30;39328 B11904.48;41486 B11904.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09774 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-154089) 1048576, degreeTerms% "09774 1;09779 -1;19028 -1;20215 -1;21098 -1;21176 -1;27497 -1;28677 -1;31386 -1;31526 -1;27761 -1;29705 -1;33310 -1;33534 -1;29736 -1;37102 -1;39138 -1;39294 -1;32145 -1;32351 -1;33326 -1;33553 -1;32356 -1;38524 -1;39152 -1;39308 -1;33319 -1;39167 -1;41132 -1;41163 -1;33566 -1;39323 -1;41183 -1;41486 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09779 B11904.57;19028 B11904.1;20215 B11904.2;21098 B11904.59;21176 B11904.4;27497 B11904.5;28677 B11904.6;31386 B11904.7;31526 B11904.8;27761 B11904.60;29705 B11904.10;33310 B11904.11;33534 B11904.12;29736 B11904.13;37102 B11904.14;39138 B11904.15;39294 B11904.16;32145 B11904.61;32351 B11904.18;33326 B11904.19;33553 B11904.20;32356 B11904.21;38524 B11904.58;39152 B11904.23;39308 B11904.24;33319 B11904.62;39167 B11904.26;41132 B11904.27;41163 B11904.28;33566 B11904.29;39323 B11904.30;41183 B11904.31;41486 B11904.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09774 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-405567) 4194304, degreeTerms% "09774 1;09778 -1;19049 -1;20224 -1;21098 -1;21176 -1;27508 -1;28686 -1;31386 -1;31526 -1;32132 -1;32336 -1;33310 -1;33534 -1;32361 -1;38514 -1;39138 -1;39294 -1;27772 -1;29730 -1;33326 -1;33553 -1;29747 -1;37120 -1;39152 -1;39308 -1;33327 -1;39172 -1;41132 -1;41163 -1;33572 -1;39328 -1;41183 -1;41486 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09778 B11904.57;19049 B11904.33;20224 B11904.34;21098 B11904.59;21176 B11904.4;27508 B11904.35;28686 B11904.36;31386 B11904.7;31526 B11904.8;32132 B11904.37;32336 B11904.38;33310 B11904.11;33534 B11904.12;32361 B11904.39;38514 B11904.40;39138 B11904.15;39294 B11904.16;27772 B11904.63;29730 B11904.42;33326 B11904.19;33553 B11904.20;29747 B11904.43;37120 B11904.44;39152 B11904.23;39308 B11904.24;33327 B11904.64;39172 B11904.46;41132 B11904.27;41163 B11904.28;33572 B11904.47;39328 B11904.48;41183 B11904.31;41486 B11904.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09774 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-13696715) 67108864, degreeTerms% "09774 1;09777 -1;18295 -1;24879 -1;27497 -1;28677 -1;27508 -1;28686 -1;31386 -1;31526 -1;20228 -1;28692 -1;29736 -1;37102 -1;32361 -1;38514 -1;39138 -1;39294 -1;20231 -1;28700 -1;32356 -1;38524 -1;29747 -1;37120 -1;39152 -1;39308 -1;21184 -1;31535 -1;33566 -1;39323 -1;33572 -1;39328 -1;41183 -1;41486 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09777 B11904.57;18295 B11904.65;24879 B11904.50;27497 B11904.5;28677 B11904.6;27508 B11904.35;28686 B11904.36;31386 B11904.7;31526 B11904.8;20228 B11904.66;28692 B11904.52;29736 B11904.13;37102 B11904.14;32361 B11904.39;38514 B11904.40;39138 B11904.15;39294 B11904.16;20231 B11904.67;28700 B11904.54;32356 B11904.21;38524 B11904.58;29747 B11904.43;37120 B11904.44;39152 B11904.23;39308 B11904.24;21184 B11904.68;31535 B11904.56;33566 B11904.29;39323 B11904.30;33572 B11904.47;39328 B11904.48;41183 B11904.31;41486 B11904.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09774 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-328043) 67108864, degreeTerms% "09774 1;09776 -1;19024 -1;27472 -1;27761 -1;29705 -1;32132 -1;32336 -1;33310 -1;33534 -1;20228 -1;28692 -1;29736 -1;37102 -1;32361 -1;38514 -1;39138 -1;39294 -1;21093 -1;31396 -1;33319 -1;39167 -1;33327 -1;39172 -1;41132 -1;41163 -1;21184 -1;31535 -1;33566 -1;39323 -1;33572 -1;39328 -1;41183 -1;41486 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09776 B11904.57;19024 B11904.69;27472 B11904.51;27761 B11904.60;29705 B11904.10;32132 B11904.37;32336 B11904.38;33310 B11904.11;33534 B11904.12;20228 B11904.66;28692 B11904.52;29736 B11904.13;37102 B11904.14;32361 B11904.39;38514 B11904.40;39138 B11904.15;39294 B11904.16;21093 B11904.70;31396 B11904.55;33319 B11904.62;39167 B11904.26;33327 B11904.64;39172 B11904.46;41132 B11904.27;41163 B11904.28;21184 B11904.68;31535 B11904.56;33566 B11904.29;39323 B11904.30;33572 B11904.47;39328 B11904.48;41183 B11904.31;41486 B11904.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09774 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-7992743) 67108864, degreeTerms% "09774 1;09775 -1;19030 -1;27484 -1;32145 -1;32351 -1;27772 -1;29730 -1;33326 -1;33553 -1;20231 -1;28700 -1;32356 -1;38524 -1;29747 -1;37120 -1;39152 -1;39308 -1;21093 -1;31396 -1;33319 -1;39167 -1;33327 -1;39172 -1;41132 -1;41163 -1;21184 -1;31535 -1;33566 -1;39323 -1;33572 -1;39328 -1;41183 -1;41486 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09775 B11904.57;19030 B11904.71;27484 B11904.53;32145 B11904.61;32351 B11904.18;27772 B11904.63;29730 B11904.42;33326 B11904.19;33553 B11904.20;20231 B11904.67;28700 B11904.54;32356 B11904.21;38524 B11904.58;29747 B11904.43;37120 B11904.44;39152 B11904.23;39308 B11904.24;21093 B11904.70;31396 B11904.55;33319 B11904.62;39167 B11904.26;33327 B11904.64;39172 B11904.46;41132 B11904.27;41163 B11904.28;21184 B11904.68;31535 B11904.56;33566 B11904.29;39323 B11904.30;33572 B11904.47;39328 B11904.48;41183 B11904.31;41486 B11904.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09781 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-515345) 33554432, degreeTerms% "09781 1;09784 -1;18287 -1;20216 -1;20220 -1;21177 -1;24877 -1;28678 -2;28682 -2;31527 -2;27473 -1;29708 -1;32339 -1;33537 -1;37104 -2;38517 -1;39298 -2;27486 -1;32349 -1;29727 -1;33550 -1;38520 -1;39302 -2;31387 -1;39146 -1;39142 -1;41164 -1;41487 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09784 B11904.72;18287 B11904.49;20216 B11904.2;20220 B11904.34;21177 B11904.4;24877 B11904.50;28678 B11904.6;28682 B11904.36;31527 B11904.8;27473 B11904.51;29708 B11904.10;32339 B11904.38;33537 B11904.12;28682 B11904.52;37104 B11904.14;38517 B11904.40;39298 B11904.16;27486 B11904.53;32349 B11904.18;29727 B11904.42;33550 B11904.20;28678 B11904.54;38520 B11904.58;37104 B11904.73;39302 B11904.24;31387 B11904.74;39146 B11904.26;39142 B11904.46;41164 B11904.28;31527 B11904.75;39302 B11904.30;39298 B11904.48;41487 B11904.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09781 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (517579) 16777216, degreeTerms% "09781 1;09782 -1;19045 -1;20216 -1;21094 -1;21177 -1;27486 -1;28678 -1;31387 -1;31527 -1;27764 -1;29708 -1;33313 -1;33537 -1;29727 -1;37104 -1;39142 -1;39298 -1;32143 -1;32349 -2;33318 -2;33550 -2;38520 -1;39146 -2;39302 -2;41133 -1;41164 -2;41487 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09782 B11904.72;19045 B11904.1;20216 B11904.2;21094 B11904.76;21177 B11904.4;27486 B11904.5;28678 B11904.6;31387 B11904.7;31527 B11904.8;27764 B11904.60;29708 B11904.10;33313 B11904.11;33537 B11904.12;29727 B11904.13;37104 B11904.14;39142 B11904.15;39298 B11904.16;32143 B11904.61;32349 B11904.18;33318 B11904.77;33550 B11904.20;32349 B11904.21;38520 B11904.58;39146 B11904.23;39302 B11904.24;33318 B11904.62;39146 B11904.26;41133 B11904.27;41164 B11904.28;33550 B11904.29;39302 B11904.30;41164 B11904.78;41487 B11904.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09781 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-6484729) 67108864, degreeTerms% "09781 1;09783 -1;19022 -1;20220 -1;21094 -1;21177 -1;27473 -1;28682 -1;31387 -1;31527 -1;32135 -1;32339 -2;33313 -2;33537 -2;38517 -1;39142 -2;39298 -2;27764 -1;29727 -1;33318 -1;33550 -1;29708 -1;37104 -1;39146 -1;39302 -1;41133 -1;41164 -2;41487 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09783 B11904.72;19022 B11904.33;20220 B11904.34;21094 B11904.76;21177 B11904.4;27473 B11904.35;28682 B11904.36;31387 B11904.7;31527 B11904.8;32135 B11904.37;32339 B11904.38;33313 B11904.11;33537 B11904.12;32339 B11904.39;38517 B11904.40;39142 B11904.15;39298 B11904.16;27764 B11904.41;29727 B11904.42;33318 B11904.77;33550 B11904.20;29708 B11904.43;37104 B11904.73;39146 B11904.23;39302 B11904.24;33313 B11904.45;39142 B11904.46;41133 B11904.27;41164 B11904.28;33537 B11904.47;39298 B11904.48;41164 B11904.78;41487 B11904.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09781 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-515345) 33554432, degreeTerms% "09781 1;09784 -1;18287 -1;24877 -1;27486 -1;28678 -2;27473 -1;28682 -2;31387 -1;31527 -2;20220 -1;29727 -1;37104 -2;32339 -1;38517 -1;39142 -1;39298 -2;20216 -1;32349 -1;38520 -1;29708 -1;39146 -1;39302 -2;21177 -1;33550 -1;33537 -1;41164 -1;41487 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09784 B11904.72;18287 B11904.49;20216 B11904.2;20220 B11904.34;21177 B11904.4;24877 B11904.50;28678 B11904.6;28682 B11904.36;31527 B11904.8;27473 B11904.51;29708 B11904.10;32339 B11904.38;33537 B11904.12;28682 B11904.52;37104 B11904.14;38517 B11904.40;39298 B11904.16;27486 B11904.53;32349 B11904.18;29727 B11904.42;33550 B11904.20;28678 B11904.54;38520 B11904.58;37104 B11904.73;39302 B11904.24;31387 B11904.74;39146 B11904.26;39142 B11904.46;41164 B11904.28;31527 B11904.75;39302 B11904.30;39298 B11904.48;41487 B11904.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09781 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-6484729) 67108864, degreeTerms% "09781 1;09783 -1;19022 -1;27473 -1;27764 -1;29708 -1;32135 -1;32339 -2;33313 -2;33537 -2;20220 -1;28682 -1;29727 -1;37104 -1;38517 -1;39142 -2;39298 -2;21094 -1;31387 -1;33318 -1;39146 -1;41133 -1;41164 -2;21177 -1;31527 -1;33550 -1;39302 -1;41487 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09783 B11904.72;19022 B11904.33;20220 B11904.34;21094 B11904.76;21177 B11904.4;27473 B11904.35;28682 B11904.36;31387 B11904.7;31527 B11904.8;32135 B11904.37;32339 B11904.38;33313 B11904.11;33537 B11904.12;32339 B11904.39;38517 B11904.40;39142 B11904.15;39298 B11904.16;27764 B11904.41;29727 B11904.42;33318 B11904.77;33550 B11904.20;29708 B11904.43;37104 B11904.73;39146 B11904.23;39302 B11904.24;33313 B11904.45;39142 B11904.46;41133 B11904.27;41164 B11904.28;33537 B11904.47;39298 B11904.48;41164 B11904.78;41487 B11904.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows11904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11920

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09781 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (517579) 16777216, degreeTerms% "09781 1;09782 -1;19045 -1;27486 -1;32143 -1;32349 -2;27764 -1;29727 -1;33318 -2;33550 -2;20216 -1;28678 -1;38520 -1;29708 -1;37104 -1;39146 -2;39302 -2;21094 -1;31387 -1;33313 -1;39142 -1;41133 -1;41164 -2;21177 -1;31527 -1;33537 -1;39298 -1;41487 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09782 B11904.72;19045 B11904.1;20216 B11904.2;21094 B11904.76;21177 B11904.4;27486 B11904.5;28678 B11904.6;31387 B11904.7;31527 B11904.8;27764 B11904.60;29708 B11904.10;33313 B11904.11;33537 B11904.12;29727 B11904.13;37104 B11904.14;39142 B11904.15;39298 B11904.16;32143 B11904.61;32349 B11904.18;33318 B11904.77;33550 B11904.20;32349 B11904.21;38520 B11904.58;39146 B11904.23;39302 B11904.24;33318 B11904.62;39146 B11904.26;41133 B11904.27;41164 B11904.28;33550 B11904.29;39302 B11904.30;41164 B11904.78;41487 B11904.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09785 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2387525) 33554432, degreeTerms% "09785 1;09791 -1;18288 -1;20217 -1;20221 -1;21178 -1;24880 -1;28679 -1;28684 -1;31528 -1;27469 -1;29706 -1;32337 -1;33536 -1;28690 -1;37106 -1;38518 -1;39299 -1;27487 -1;32350 -1;29729 -1;33551 -1;28704 -1;38521 -1;37117 -1;39303 -1;31393 -1;39162 -1;39187 -1;41165 -1;31532 -1;39318 -1;39343 -1;41488 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09791 B11904.57;18288 B11904.49;20217 B11904.2;20221 B11904.34;21178 B11904.4;24880 B11904.50;28679 B11904.6;28684 B11904.36;31528 B11904.8;27469 B11904.51;29706 B11904.10;32337 B11904.38;33536 B11904.12;28690 B11904.52;37106 B11904.14;38518 B11904.40;39299 B11904.16;27487 B11904.53;32350 B11904.18;29729 B11904.42;33551 B11904.20;28704 B11904.54;38521 B11904.58;37117 B11904.44;39303 B11904.24;31393 B11904.55;39162 B11904.26;39187 B11904.46;41165 B11904.28;31532 B11904.56;39318 B11904.30;39343 B11904.48;41488 B11904.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09785 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-252917) 8388608, degreeTerms% "09785 1;09790 -1;19046 -1;20217 -1;21099 -1;21178 -1;27505 -1;28679 -1;31389 -1;31528 -1;27758 -1;29706 -1;33312 -1;33536 -1;29735 -1;37106 -1;39143 -1;39299 -1;32144 -1;32350 -1;33324 -1;33551 -1;32355 -1;38521 -1;39147 -1;39303 -1;33316 -1;39162 -1;41134 -1;41165 -1;33564 -1;39318 -1;41181 -1;41488 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09790 B11904.57;19046 B11904.1;20217 B11904.2;21099 B11904.59;21178 B11904.4;27505 B11904.5;28679 B11904.6;31389 B11904.7;31528 B11904.8;27758 B11904.60;29706 B11904.10;33312 B11904.11;33536 B11904.12;29735 B11904.13;37106 B11904.14;39143 B11904.15;39299 B11904.16;32144 B11904.61;32350 B11904.18;33324 B11904.19;33551 B11904.20;32355 B11904.21;38521 B11904.58;39147 B11904.23;39303 B11904.24;33316 B11904.62;39162 B11904.26;41134 B11904.27;41165 B11904.28;33564 B11904.29;39318 B11904.30;41181 B11904.31;41488 B11904.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09785 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3818183) 33554432, degreeTerms% "09785 1;09789 -1;19029 -1;20221 -1;21099 -1;21178 -1;27499 -1;28684 -1;31389 -1;31528 -1;32133 -1;32337 -1;33312 -1;33536 -1;32365 -1;38518 -1;39143 -1;39299 -1;27771 -1;29729 -1;33324 -1;33551 -1;29750 -1;37117 -1;39147 -1;39303 -1;33331 -1;39187 -1;41134 -1;41165 -1;33579 -1;39343 -1;41181 -1;41488 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09789 B11904.57;19029 B11904.33;20221 B11904.34;21099 B11904.59;21178 B11904.4;27499 B11904.35;28684 B11904.36;31389 B11904.7;31528 B11904.8;32133 B11904.37;32337 B11904.38;33312 B11904.11;33536 B11904.12;32365 B11904.39;38518 B11904.40;39143 B11904.15;39299 B11904.16;27771 B11904.41;29729 B11904.42;33324 B11904.19;33551 B11904.20;29750 B11904.43;37117 B11904.44;39147 B11904.23;39303 B11904.24;33331 B11904.64;39187 B11904.46;41134 B11904.27;41165 B11904.28;33579 B11904.47;39343 B11904.48;41181 B11904.31;41488 B11904.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09785 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-888653) 4194304, degreeTerms% "09785 1;09788 -1;18293 -1;24880 -1;27505 -1;28679 -1;27499 -1;28684 -1;31389 -1;31528 -1;20226 -1;28690 -1;29735 -1;37106 -1;32365 -1;38518 -1;39143 -1;39299 -1;20234 -1;28704 -1;32355 -1;38521 -1;29750 -1;37117 -1;39147 -1;39303 -1;21181 -1;31532 -1;33564 -1;39318 -1;33579 -1;39343 -1;41181 -1;41488 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09788 B11904.57;18293 B11904.65;24880 B11904.50;27505 B11904.5;28679 B11904.6;27499 B11904.35;28684 B11904.36;31389 B11904.7;31528 B11904.8;20226 B11904.66;28690 B11904.52;29735 B11904.13;37106 B11904.14;32365 B11904.39;38518 B11904.40;39143 B11904.15;39299 B11904.16;20234 B11904.67;28704 B11904.54;32355 B11904.21;38521 B11904.58;29750 B11904.43;37117 B11904.44;39147 B11904.23;39303 B11904.24;21181 B11904.68;31532 B11904.56;33564 B11904.29;39318 B11904.30;33579 B11904.47;39343 B11904.48;41181 B11904.31;41488 B11904.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09785 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1637689) 16777216, degreeTerms% "09785 1;09787 -1;19018 -1;27469 -1;27758 -1;29706 -1;32133 -1;32337 -1;33312 -1;33536 -1;20226 -1;28690 -1;29735 -1;37106 -1;32365 -1;38518 -1;39143 -1;39299 -1;21091 -1;31393 -1;33316 -1;39162 -1;33331 -1;39187 -1;41134 -1;41165 -1;21181 -1;31532 -1;33564 -1;39318 -1;33579 -1;39343 -1;41181 -1;41488 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09787 B11904.57;19018 B11904.69;27469 B11904.51;27758 B11904.60;29706 B11904.10;32133 B11904.37;32337 B11904.38;33312 B11904.11;33536 B11904.12;20226 B11904.66;28690 B11904.52;29735 B11904.13;37106 B11904.14;32365 B11904.39;38518 B11904.40;39143 B11904.15;39299 B11904.16;21091 B11904.70;31393 B11904.55;33316 B11904.62;39162 B11904.26;33331 B11904.64;39187 B11904.46;41134 B11904.27;41165 B11904.28;21181 B11904.68;31532 B11904.56;33564 B11904.29;39318 B11904.30;33579 B11904.47;39343 B11904.48;41181 B11904.31;41488 B11904.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09785 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2530675) 33554432, degreeTerms% "09785 1;09786 -1;19051 -1;27487 -1;32144 -1;32350 -1;27771 -1;29729 -1;33324 -1;33551 -1;20234 -1;28704 -1;32355 -1;38521 -1;29750 -1;37117 -1;39147 -1;39303 -1;21091 -1;31393 -1;33316 -1;39162 -1;33331 -1;39187 -1;41134 -1;41165 -1;21181 -1;31532 -1;33564 -1;39318 -1;33579 -1;39343 -1;41181 -1;41488 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09786 B11904.57;19051 B11904.71;27487 B11904.53;32144 B11904.61;32350 B11904.18;27771 B11904.41;29729 B11904.42;33324 B11904.19;33551 B11904.20;20234 B11904.67;28704 B11904.54;32355 B11904.21;38521 B11904.58;29750 B11904.43;37117 B11904.44;39147 B11904.23;39303 B11904.24;21091 B11904.70;31393 B11904.55;33316 B11904.62;39162 B11904.26;33331 B11904.64;39187 B11904.46;41134 B11904.27;41165 B11904.28;21181 B11904.68;31532 B11904.56;33564 B11904.29;39318 B11904.30;33579 B11904.47;39343 B11904.48;41181 B11904.31;41488 B11904.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09792 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1892659) 67108864, degreeTerms% "09792 1;09795 -1;18296 -1;20229 -1;20235 -1;21185 -1;24884 -1;28699 -2;28706 -2;31537 -2;27507 -1;29744 -1;32359 -1;33569 -1;37125 -2;38525 -1;39324 -2;27495 -1;32363 -1;29748 -1;33578 -1;38531 -1;39344 -2;31403 -1;39188 -1;39168 -1;41184 -1;41489 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09795 B11904.72;18296 B11904.49;20229 B11904.2;20235 B11904.34;21185 B11904.4;24884 B11904.50;28699 B11904.6;28706 B11904.36;31537 B11904.8;27507 B11904.51;29744 B11904.10;32359 B11904.38;33569 B11904.12;28706 B11904.52;37125 B11904.14;38525 B11904.40;39324 B11904.16;27495 B11904.53;32363 B11904.18;29748 B11904.42;33578 B11904.20;28699 B11904.54;38531 B11904.58;37125 B11904.73;39344 B11904.24;31403 B11904.74;39188 B11904.26;39168 B11904.46;41184 B11904.28;31537 B11904.75;39344 B11904.30;39324 B11904.48;41489 B11904.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09792 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-8899273) 67108864, degreeTerms% "09792 1;09793 -1;19025 -1;20229 -1;21095 -1;21185 -1;27495 -1;28699 -1;31403 -1;31537 -1;27766 -1;29744 -1;33323 -1;33569 -1;29748 -1;37125 -1;39168 -1;39324 -1;32151 -1;32363 -2;33329 -2;33578 -2;38531 -1;39188 -2;39344 -2;41141 -1;41184 -2;41489 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09793 B11904.72;19025 B11904.1;20229 B11904.2;21095 B11904.79;21185 B11904.4;27495 B11904.5;28699 B11904.6;31403 B11904.7;31537 B11904.8;27766 B11904.9;29744 B11904.10;33323 B11904.80;33569 B11904.12;29748 B11904.13;37125 B11904.14;39168 B11904.15;39324 B11904.16;32151 B11904.61;32363 B11904.18;33329 B11904.77;33578 B11904.20;32363 B11904.21;38531 B11904.58;39188 B11904.23;39344 B11904.24;33329 B11904.62;39188 B11904.26;41141 B11904.27;41184 B11904.28;33578 B11904.29;39344 B11904.30;41184 B11904.78;41489 B11904.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09792 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (376875) 67108864, degreeTerms% "09792 1;09794 -1;19052 -1;20235 -1;21095 -1;21185 -1;27507 -1;28706 -1;31403 -1;31537 -1;32148 -1;32359 -2;33323 -2;33569 -2;38525 -1;39168 -2;39324 -2;27766 -1;29748 -1;33329 -1;33578 -1;29744 -1;37125 -1;39188 -1;39344 -1;41141 -1;41184 -2;41489 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09794 B11904.72;19052 B11904.33;20235 B11904.34;21095 B11904.79;21185 B11904.4;27507 B11904.35;28706 B11904.36;31403 B11904.7;31537 B11904.8;32148 B11904.37;32359 B11904.38;33323 B11904.80;33569 B11904.12;32359 B11904.39;38525 B11904.40;39168 B11904.15;39324 B11904.16;27766 B11904.63;29748 B11904.42;33329 B11904.77;33578 B11904.20;29744 B11904.43;37125 B11904.73;39188 B11904.23;39344 B11904.24;33323 B11904.64;39168 B11904.46;41141 B11904.27;41184 B11904.28;33569 B11904.47;39324 B11904.48;41184 B11904.78;41489 B11904.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09792 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1892659) 67108864, degreeTerms% "09792 1;09795 -1;18296 -1;24884 -1;27495 -1;28699 -2;27507 -1;28706 -2;31403 -1;31537 -2;20235 -1;29748 -1;37125 -2;32359 -1;38525 -1;39168 -1;39324 -2;20229 -1;32363 -1;38531 -1;29744 -1;39188 -1;39344 -2;21185 -1;33578 -1;33569 -1;41184 -1;41489 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09795 B11904.72;18296 B11904.49;20229 B11904.2;20235 B11904.34;21185 B11904.4;24884 B11904.50;28699 B11904.6;28706 B11904.36;31537 B11904.8;27507 B11904.51;29744 B11904.10;32359 B11904.38;33569 B11904.12;28706 B11904.52;37125 B11904.14;38525 B11904.40;39324 B11904.16;27495 B11904.53;32363 B11904.18;29748 B11904.42;33578 B11904.20;28699 B11904.54;38531 B11904.58;37125 B11904.73;39344 B11904.24;31403 B11904.74;39188 B11904.26;39168 B11904.46;41184 B11904.28;31537 B11904.75;39344 B11904.30;39324 B11904.48;41489 B11904.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09792 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (376875) 67108864, degreeTerms% "09792 1;09794 -1;19052 -1;27507 -1;27766 -1;29744 -1;32148 -1;32359 -2;33323 -2;33569 -2;20235 -1;28706 -1;29748 -1;37125 -1;38525 -1;39168 -2;39324 -2;21095 -1;31403 -1;33329 -1;39188 -1;41141 -1;41184 -2;21185 -1;31537 -1;33578 -1;39344 -1;41489 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09794 B11904.72;19052 B11904.33;20235 B11904.34;21095 B11904.79;21185 B11904.4;27507 B11904.35;28706 B11904.36;31403 B11904.7;31537 B11904.8;32148 B11904.37;32359 B11904.38;33323 B11904.80;33569 B11904.12;32359 B11904.39;38525 B11904.40;39168 B11904.15;39324 B11904.16;27766 B11904.63;29748 B11904.42;33329 B11904.77;33578 B11904.20;29744 B11904.43;37125 B11904.73;39188 B11904.23;39344 B11904.24;33323 B11904.64;39168 B11904.46;41141 B11904.27;41184 B11904.28;33569 B11904.47;39324 B11904.48;41184 B11904.78;41489 B11904.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09792 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-8899273) 67108864, degreeTerms% "09792 1;09793 -1;19025 -1;27495 -1;32151 -1;32363 -2;27766 -1;29748 -1;33329 -2;33578 -2;20229 -1;28699 -1;38531 -1;29744 -1;37125 -1;39188 -2;39344 -2;21095 -1;31403 -1;33323 -1;39168 -1;41141 -1;41184 -2;21185 -1;31537 -1;33569 -1;39324 -1;41489 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09793 B11904.72;19025 B11904.1;20229 B11904.2;21095 B11904.79;21185 B11904.4;27495 B11904.5;28699 B11904.6;31403 B11904.7;31537 B11904.8;27766 B11904.9;29744 B11904.10;33323 B11904.80;33569 B11904.12;29748 B11904.13;37125 B11904.14;39168 B11904.15;39324 B11904.16;32151 B11904.61;32363 B11904.18;33329 B11904.77;33578 B11904.20;32363 B11904.21;38531 B11904.58;39188 B11904.23;39344 B11904.24;33329 B11904.62;39188 B11904.26;41141 B11904.27;41184 B11904.28;33578 B11904.29;39344 B11904.30;41184 B11904.78;41489 B11904.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09796 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-17219311) 67108864, degreeTerms% "09796 1;09798 -1;18297 -1;20232 -2;21186 -1;24885 -1;28701 -4;31538 -2;27498 -2;29745 -2;32360 -2;33571 -2;37126 -2;38527 -2;39329 -4;31404 -1;39173 -2;41185 -1;41490 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09798 B11904.0;18297 B11904.49;20232 B11904.2;20232 B11904.34;21186 B11904.4;24885 B11904.50;28701 B11904.6;28701 B11904.36;31538 B11904.8;27498 B11904.51;29745 B11904.10;32360 B11904.38;33571 B11904.12;28701 B11904.52;37126 B11904.14;38527 B11904.40;39329 B11904.16;27498 B11904.53;32360 B11904.18;29745 B11904.42;33571 B11904.20;28701 B11904.54;38527 B11904.58;37126 B11904.44;39329 B11904.24;31404 B11904.55;39173 B11904.26;39173 B11904.46;41185 B11904.28;31538 B11904.56;39329 B11904.30;39329 B11904.48;41490 B11904.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09796 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1493179) 67108864, degreeTerms% "09796 1;09797 -1;19031 -1;20232 -1;21097 -1;21186 -1;27498 -1;28701 -1;31404 -1;31538 -1;27768 -1;29745 -2;33325 -3;33571 -3;37126 -1;39173 -3;39329 -3;32149 -1;32360 -2;38527 -1;41142 -1;41185 -2;41490 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09797 B11904.72;19031 B11904.1;20232 B11904.2;21097 B11904.81;21186 B11904.4;27498 B11904.5;28701 B11904.6;31404 B11904.7;31538 B11904.8;27768 B11904.9;29745 B11904.10;33325 B11904.80;33571 B11904.12;29745 B11904.13;37126 B11904.14;39173 B11904.15;39329 B11904.16;32149 B11904.61;32360 B11904.18;33325 B11904.77;33571 B11904.20;32360 B11904.21;38527 B11904.58;39173 B11904.23;39329 B11904.24;33325 B11904.62;39173 B11904.26;41142 B11904.27;41185 B11904.28;33571 B11904.29;39329 B11904.30;41185 B11904.31;41490 B11904.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09796 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1493179) 67108864, degreeTerms% "09796 1;09797 -1;19031 -1;20232 -1;21097 -1;21186 -1;27498 -1;28701 -1;31404 -1;31538 -1;32149 -1;32360 -2;33325 -3;33571 -3;38527 -1;39173 -3;39329 -3;27768 -1;29745 -2;37126 -1;41142 -1;41185 -2;41490 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09797 B11904.72;19031 B11904.1;20232 B11904.2;21097 B11904.81;21186 B11904.4;27498 B11904.5;28701 B11904.6;31404 B11904.7;31538 B11904.8;27768 B11904.9;29745 B11904.10;33325 B11904.80;33571 B11904.12;29745 B11904.13;37126 B11904.14;39173 B11904.15;39329 B11904.16;32149 B11904.61;32360 B11904.18;33325 B11904.77;33571 B11904.20;32360 B11904.21;38527 B11904.58;39173 B11904.23;39329 B11904.24;33325 B11904.62;39173 B11904.26;41142 B11904.27;41185 B11904.28;33571 B11904.29;39329 B11904.30;41185 B11904.31;41490 B11904.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11936

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09796 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-17219311) 67108864, degreeTerms% "09796 1;09798 -1;18297 -1;24885 -1;27498 -2;28701 -4;31404 -1;31538 -2;20232 -2;29745 -2;37126 -2;32360 -2;38527 -2;39173 -2;39329 -4;21186 -1;33571 -2;41185 -1;41490 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09798 B11904.0;18297 B11904.49;20232 B11904.2;20232 B11904.34;21186 B11904.4;24885 B11904.50;28701 B11904.6;28701 B11904.36;31538 B11904.8;27498 B11904.51;29745 B11904.10;32360 B11904.38;33571 B11904.12;28701 B11904.52;37126 B11904.14;38527 B11904.40;39329 B11904.16;27498 B11904.53;32360 B11904.18;29745 B11904.42;33571 B11904.20;28701 B11904.54;38527 B11904.58;37126 B11904.44;39329 B11904.24;31404 B11904.55;39173 B11904.26;39173 B11904.46;41185 B11904.28;31538 B11904.56;39329 B11904.30;39329 B11904.48;41490 B11904.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09796 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1493179) 67108864, degreeTerms% "09796 1;09797 -1;19031 -1;27498 -1;27768 -1;29745 -2;32149 -1;32360 -2;33325 -3;33571 -3;20232 -1;28701 -1;37126 -1;38527 -1;39173 -3;39329 -3;21097 -1;31404 -1;41142 -1;41185 -2;21186 -1;31538 -1;41490 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09797 B11904.72;19031 B11904.1;20232 B11904.2;21097 B11904.81;21186 B11904.4;27498 B11904.5;28701 B11904.6;31404 B11904.7;31538 B11904.8;27768 B11904.9;29745 B11904.10;33325 B11904.80;33571 B11904.12;29745 B11904.13;37126 B11904.14;39173 B11904.15;39329 B11904.16;32149 B11904.61;32360 B11904.18;33325 B11904.77;33571 B11904.20;32360 B11904.21;38527 B11904.58;39173 B11904.23;39329 B11904.24;33325 B11904.62;39173 B11904.26;41142 B11904.27;41185 B11904.28;33571 B11904.29;39329 B11904.30;41185 B11904.31;41490 B11904.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1884, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09796 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1493179) 67108864, degreeTerms% "09796 1;09797 -1;19031 -1;27498 -1;32149 -1;32360 -2;27768 -1;29745 -2;33325 -3;33571 -3;20232 -1;28701 -1;38527 -1;37126 -1;39173 -3;39329 -3;21097 -1;31404 -1;41142 -1;41185 -2;21186 -1;31538 -1;41490 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09797 B11904.72;19031 B11904.1;20232 B11904.2;21097 B11904.81;21186 B11904.4;27498 B11904.5;28701 B11904.6;31404 B11904.7;31538 B11904.8;27768 B11904.9;29745 B11904.10;33325 B11904.80;33571 B11904.12;29745 B11904.13;37126 B11904.14;39173 B11904.15;39329 B11904.16;32149 B11904.61;32360 B11904.18;33325 B11904.77;33571 B11904.20;32360 B11904.21;38527 B11904.58;39173 B11904.23;39329 B11904.24;33325 B11904.62;39173 B11904.26;41142 B11904.27;41185 B11904.28;33571 B11904.29;39329 B11904.30;41185 B11904.31;41490 B11904.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09799 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1021569) 67108864, degreeTerms% "09799 1;09805 -1;18298 -1;20236 -1;20275 -1;21187 -1;24941 -1;28709 -1;28775 -1;31541 -1;27565 -1;29754 -1;32370 -1;33584 -1;32764 -1;37127 -1;38532 -1;39345 -1;27654 -1;32418 -1;29820 -1;33662 -1;34982 -1;38610 -1;37406 -1;39618 -1;38826 -1;40911 -1;41004 -1;41277 -1;39339 -1;41500 -1;41595 -1;41797 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09805 B11904.82;18298 B11904.83;20236 B11904.84;20275 B11904.85;21187 B11904.86;24941 B11904.87;28709 B11904.88;28775 B11904.89;31541 B11904.90;27565 B11904.91;29754 B11904.92;32370 B11904.93;33584 B11904.94;32764 B11904.95;37127 B11904.96;38532 B11904.97;39345 B11904.98;27654 B11904.99;32418 B11904.100;29820 B11904.101;33662 B11904.102;34982 B11904.103;38610 B11904.104;37406 B11904.105;39618 B11904.106;38826 B11904.107;40911 B11904.108;41004 B11904.109;41277 B11904.110;39339 B11904.111;41500 B11904.112;41595 B11904.113;41797 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09799 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-492129) 33554432, degreeTerms% "09799 1;09804 -1;19053 -1;20236 -1;21100 -1;21187 -1;27726 -1;28709 -1;31407 -1;31541 -1;27813 -1;29754 -1;33336 -1;33584 -1;33217 -1;37127 -1;39189 -1;39345 -1;32210 -1;32418 -1;33374 -1;33662 -1;38494 -1;38610 -1;39436 -1;39618 -1;39179 -1;40911 -1;41186 -1;41277 -1;40405 -1;41500 -1;41692 -1;41797 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09804 B11904.82;19053 B11904.115;20236 B11904.84;21100 B11904.116;21187 B11904.86;27726 B11904.117;28709 B11904.88;31407 B11904.118;31541 B11904.90;27813 B11904.119;29754 B11904.92;33336 B11904.120;33584 B11904.94;33217 B11904.121;37127 B11904.96;39189 B11904.122;39345 B11904.98;32210 B11904.123;32418 B11904.100;33374 B11904.124;33662 B11904.102;38494 B11904.125;38610 B11904.104;39436 B11904.126;39618 B11904.106;39179 B11904.127;40911 B11904.108;41186 B11904.128;41277 B11904.110;40405 B11904.129;41500 B11904.112;41692 B11904.130;41797 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09799 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-527199) 33554432, degreeTerms% "09799 1;09803 -1;19529 -1;20275 -1;21100 -1;21187 -1;28312 -1;28775 -1;31407 -1;31541 -1;32155 -1;32370 -1;33336 -1;33584 -1;38446 -1;38532 -1;39189 -1;39345 -1;29116 -1;29820 -1;33374 -1;33662 -1;37271 -1;37406 -1;39436 -1;39618 -1;40954 -1;41004 -1;41186 -1;41277 -1;41546 -1;41595 -1;41692 -1;41797 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09803 B11904.82;19529 B11904.131;20275 B11904.85;21100 B11904.116;21187 B11904.86;28312 B11904.132;28775 B11904.89;31407 B11904.118;31541 B11904.90;32155 B11904.133;32370 B11904.93;33336 B11904.120;33584 B11904.94;38446 B11904.134;38532 B11904.97;39189 B11904.122;39345 B11904.98;29116 B11904.135;29820 B11904.101;33374 B11904.124;33662 B11904.102;37271 B11904.136;37406 B11904.105;39436 B11904.126;39618 B11904.106;40954 B11904.137;41004 B11904.109;41186 B11904.128;41277 B11904.110;41546 B11904.138;41595 B11904.113;41692 B11904.130;41797 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09799 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-903915) 33554432, degreeTerms% "09799 1;09802 -1;22265 -1;24941 -1;27726 -1;28709 -1;28312 -1;28775 -1;31407 -1;31541 -1;23722 -1;32764 -1;33217 -1;37127 -1;38446 -1;38532 -1;39189 -1;39345 -1;28708 -1;34982 -1;38494 -1;38610 -1;37271 -1;37406 -1;39436 -1;39618 -1;33583 -1;39339 -1;40405 -1;41500 -1;41546 -1;41595 -1;41692 -1;41797 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09802 B11904.82;22265 B11904.139;24941 B11904.87;27726 B11904.117;28709 B11904.88;28312 B11904.132;28775 B11904.89;31407 B11904.118;31541 B11904.90;23722 B11904.140;32764 B11904.95;33217 B11904.121;37127 B11904.96;38446 B11904.134;38532 B11904.97;39189 B11904.122;39345 B11904.98;28708 B11904.141;34982 B11904.103;38494 B11904.125;38610 B11904.104;37271 B11904.136;37406 B11904.105;39436 B11904.126;39618 B11904.106;33583 B11904.142;39339 B11904.111;40405 B11904.129;41500 B11904.112;41546 B11904.138;41595 B11904.113;41692 B11904.130;41797 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09799 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-600671) 67108864, degreeTerms% "09799 1;09801 -1;22748 -1;27565 -1;27813 -1;29754 -1;32155 -1;32370 -1;33336 -1;33584 -1;23722 -1;32764 -1;33217 -1;37127 -1;38446 -1;38532 -1;39189 -1;39345 -1;31406 -1;38826 -1;39179 -1;40911 -1;40954 -1;41004 -1;41186 -1;41277 -1;33583 -1;39339 -1;40405 -1;41500 -1;41546 -1;41595 -1;41692 -1;41797 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09801 B11904.82;22748 B11904.143;27565 B11904.91;27813 B11904.119;29754 B11904.92;32155 B11904.133;32370 B11904.93;33336 B11904.120;33584 B11904.94;23722 B11904.140;32764 B11904.95;33217 B11904.121;37127 B11904.96;38446 B11904.134;38532 B11904.97;39189 B11904.122;39345 B11904.98;31406 B11904.144;38826 B11904.107;39179 B11904.127;40911 B11904.108;40954 B11904.137;41004 B11904.109;41186 B11904.128;41277 B11904.110;33583 B11904.142;39339 B11904.111;40405 B11904.129;41500 B11904.112;41546 B11904.138;41595 B11904.113;41692 B11904.130;41797 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09799 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-319645) 16777216, degreeTerms% "09799 1;09800 -1;26017 -1;27654 -1;32210 -1;32418 -1;29116 -1;29820 -1;33374 -1;33662 -1;28708 -1;34982 -1;38494 -1;38610 -1;37271 -1;37406 -1;39436 -1;39618 -1;31406 -1;38826 -1;39179 -1;40911 -1;40954 -1;41004 -1;41186 -1;41277 -1;33583 -1;39339 -1;40405 -1;41500 -1;41546 -1;41595 -1;41692 -1;41797 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09800 B11904.82;26017 B11904.145;27654 B11904.99;32210 B11904.123;32418 B11904.100;29116 B11904.135;29820 B11904.101;33374 B11904.124;33662 B11904.102;28708 B11904.141;34982 B11904.103;38494 B11904.125;38610 B11904.104;37271 B11904.136;37406 B11904.105;39436 B11904.126;39618 B11904.106;31406 B11904.144;38826 B11904.107;39179 B11904.127;40911 B11904.108;40954 B11904.137;41004 B11904.109;41186 B11904.128;41277 B11904.110;33583 B11904.142;39339 B11904.111;40405 B11904.129;41500 B11904.112;41546 B11904.138;41595 B11904.113;41692 B11904.130;41797 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09806 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-67493) 33554432, degreeTerms% "09806 1;09812 -1;18299 -1;20237 -1;20276 -1;21188 -1;24932 -1;28710 -1;28776 -1;31542 -1;27566 -1;29756 -1;32372 -1;33587 -1;32715 -1;37128 -1;38534 -1;39347 -1;27646 -1;32420 -1;29823 -1;33665 -1;34964 -1;38612 -1;37397 -1;39619 -1;38804 -1;40914 -1;41005 -1;41278 -1;39276 -1;41501 -1;41596 -1;41798 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09812 B11904.82;18299 B11904.83;20237 B11904.84;20276 B11904.85;21188 B11904.86;24932 B11904.87;28710 B11904.88;28776 B11904.89;31542 B11904.90;27566 B11904.91;29756 B11904.92;32372 B11904.93;33587 B11904.94;32715 B11904.95;37128 B11904.96;38534 B11904.97;39347 B11904.98;27646 B11904.99;32420 B11904.100;29823 B11904.101;33665 B11904.102;34964 B11904.103;38612 B11904.104;37397 B11904.146;39619 B11904.106;38804 B11904.147;40914 B11904.108;41005 B11904.109;41278 B11904.110;39276 B11904.111;41501 B11904.112;41596 B11904.113;41798 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09806 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (3199) 16777216, degreeTerms% "09806 1;09811 -1;19057 -1;20237 -1;21101 -1;21188 -1;27730 -1;28710 -1;31408 -1;31542 -1;27820 -1;29756 -1;33338 -1;33587 -1;33178 -1;37128 -1;39190 -1;39347 -1;32212 -1;32420 -1;33376 -1;33665 -1;38495 -1;38612 -1;39437 -1;39619 -1;39164 -1;40914 -1;41187 -1;41278 -1;40380 -1;41501 -1;41693 -1;41798 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09811 B11904.82;19057 B11904.115;20237 B11904.84;21101 B11904.116;21188 B11904.86;27730 B11904.117;28710 B11904.88;31408 B11904.118;31542 B11904.90;27820 B11904.119;29756 B11904.92;33338 B11904.120;33587 B11904.94;33178 B11904.121;37128 B11904.96;39190 B11904.122;39347 B11904.98;32212 B11904.123;32420 B11904.100;33376 B11904.124;33665 B11904.102;38495 B11904.125;38612 B11904.104;39437 B11904.126;39619 B11904.106;39164 B11904.127;40914 B11904.108;41187 B11904.128;41278 B11904.110;40380 B11904.129;41501 B11904.112;41693 B11904.130;41798 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09806 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-185989) 4194304, degreeTerms% "09806 1;09810 -1;19530 -1;20276 -1;21101 -1;21188 -1;28313 -1;28776 -1;31408 -1;31542 -1;32157 -1;32372 -1;33338 -1;33587 -1;38447 -1;38534 -1;39190 -1;39347 -1;29117 -1;29823 -1;33376 -1;33665 -1;37252 -1;37397 -1;39437 -1;39619 -1;40955 -1;41005 -1;41187 -1;41278 -1;41547 -1;41596 -1;41693 -1;41798 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09810 B11904.82;19530 B11904.131;20276 B11904.85;21101 B11904.116;21188 B11904.86;28313 B11904.132;28776 B11904.89;31408 B11904.118;31542 B11904.90;32157 B11904.133;32372 B11904.93;33338 B11904.120;33587 B11904.94;38447 B11904.134;38534 B11904.97;39190 B11904.122;39347 B11904.98;29117 B11904.135;29823 B11904.101;33376 B11904.124;33665 B11904.102;37252 B11904.136;37397 B11904.146;39437 B11904.126;39619 B11904.106;40955 B11904.148;41005 B11904.109;41187 B11904.128;41278 B11904.110;41547 B11904.138;41596 B11904.113;41693 B11904.130;41798 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09806 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-522291) 16777216, degreeTerms% "09806 1;09809 -1;22232 -1;24932 -1;27730 -1;28710 -1;28313 -1;28776 -1;31408 -1;31542 -1;23694 -1;32715 -1;33178 -1;37128 -1;38447 -1;38534 -1;39190 -1;39347 -1;28663 -1;34964 -1;38495 -1;38612 -1;37252 -1;37397 -1;39437 -1;39619 -1;33528 -1;39276 -1;40380 -1;41501 -1;41547 -1;41596 -1;41693 -1;41798 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09809 B11904.82;22232 B11904.139;24932 B11904.87;27730 B11904.117;28710 B11904.88;28313 B11904.132;28776 B11904.89;31408 B11904.118;31542 B11904.90;23694 B11904.140;32715 B11904.95;33178 B11904.121;37128 B11904.96;38447 B11904.134;38534 B11904.97;39190 B11904.122;39347 B11904.98;28663 B11904.141;34964 B11904.103;38495 B11904.125;38612 B11904.104;37252 B11904.136;37397 B11904.146;39437 B11904.126;39619 B11904.106;33528 B11904.142;39276 B11904.111;40380 B11904.129;41501 B11904.112;41547 B11904.138;41596 B11904.113;41693 B11904.130;41798 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09806 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2403549) 33554432, degreeTerms% "09806 1;09808 -1;22736 -1;27566 -1;27820 -1;29756 -1;32157 -1;32372 -1;33338 -1;33587 -1;23694 -1;32715 -1;33178 -1;37128 -1;38447 -1;38534 -1;39190 -1;39347 -1;31397 -1;38804 -1;39164 -1;40914 -1;40955 -1;41005 -1;41187 -1;41278 -1;33528 -1;39276 -1;40380 -1;41501 -1;41547 -1;41596 -1;41693 -1;41798 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09808 B11904.82;22736 B11904.143;27566 B11904.91;27820 B11904.119;29756 B11904.92;32157 B11904.133;32372 B11904.93;33338 B11904.120;33587 B11904.94;23694 B11904.140;32715 B11904.95;33178 B11904.121;37128 B11904.96;38447 B11904.134;38534 B11904.97;39190 B11904.122;39347 B11904.98;31397 B11904.144;38804 B11904.147;39164 B11904.127;40914 B11904.108;40955 B11904.148;41005 B11904.109;41187 B11904.128;41278 B11904.110;33528 B11904.142;39276 B11904.111;40380 B11904.129;41501 B11904.112;41547 B11904.138;41596 B11904.113;41693 B11904.130;41798 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09806 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-101293) 33554432, degreeTerms% "09806 1;09807 -1;26008 -1;27646 -1;32212 -1;32420 -1;29117 -1;29823 -1;33376 -1;33665 -1;28663 -1;34964 -1;38495 -1;38612 -1;37252 -1;37397 -1;39437 -1;39619 -1;31397 -1;38804 -1;39164 -1;40914 -1;40955 -1;41005 -1;41187 -1;41278 -1;33528 -1;39276 -1;40380 -1;41501 -1;41547 -1;41596 -1;41693 -1;41798 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09807 B11904.82;26008 B11904.145;27646 B11904.99;32212 B11904.123;32420 B11904.100;29117 B11904.135;29823 B11904.101;33376 B11904.124;33665 B11904.102;28663 B11904.141;34964 B11904.103;38495 B11904.125;38612 B11904.104;37252 B11904.136;37397 B11904.146;39437 B11904.126;39619 B11904.106;31397 B11904.144;38804 B11904.147;39164 B11904.127;40914 B11904.108;40955 B11904.148;41005 B11904.109;41187 B11904.128;41278 B11904.110;33528 B11904.142;39276 B11904.111;40380 B11904.129;41501 B11904.112;41547 B11904.138;41596 B11904.113;41693 B11904.130;41798 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09813 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-495) 262144, degreeTerms% "09813 1;09819 -1;18300 -1;20238 -1;20278 -1;21189 -1;24942 -1;28712 -1;28779 -1;31543 -1;27556 -1;29755 -1;32371 -1;33586 -1;32749 -1;37129 -1;38535 -1;39348 -1;27655 -1;32421 -1;29824 -1;33666 -1;34977 -1;38614 -1;37408 -1;39621 -1;38803 -1;40913 -1;41007 -1;41279 -1;39314 -1;41502 -1;41598 -1;41799 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09819 B11904.82;18300 B11904.83;20238 B11904.84;20278 B11904.85;21189 B11904.86;24942 B11904.87;28712 B11904.88;28779 B11904.89;31543 B11904.90;27556 B11904.91;29755 B11904.92;32371 B11904.93;33586 B11904.94;32749 B11904.95;37129 B11904.96;38535 B11904.97;39348 B11904.98;27655 B11904.99;32421 B11904.100;29824 B11904.101;33666 B11904.102;34977 B11904.103;38614 B11904.104;37408 B11904.105;39621 B11904.106;38803 B11904.107;40913 B11904.108;41007 B11904.109;41279 B11904.110;39314 B11904.111;41502 B11904.112;41598 B11904.113;41799 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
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

end EN.Certificate.ReplayDegreeRows.Rows11936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11952

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09813 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-182593) 67108864, degreeTerms% "09813 1;09818 -1;19058 -1;20238 -1;21102 -1;21189 -1;27731 -1;28712 -1;31409 -1;31543 -1;27817 -1;29755 -1;33337 -1;33586 -1;33202 -1;37129 -1;39191 -1;39348 -1;32213 -1;32421 -1;33377 -1;33666 -1;38497 -1;38614 -1;39439 -1;39621 -1;39130 -1;40913 -1;41188 -1;41279 -1;40394 -1;41502 -1;41694 -1;41799 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09818 B11904.82;19058 B11904.115;20238 B11904.84;21102 B11904.116;21189 B11904.86;27731 B11904.117;28712 B11904.88;31409 B11904.118;31543 B11904.90;27817 B11904.119;29755 B11904.92;33337 B11904.120;33586 B11904.94;33202 B11904.121;37129 B11904.96;39191 B11904.122;39348 B11904.98;32213 B11904.123;32421 B11904.100;33377 B11904.124;33666 B11904.102;38497 B11904.125;38614 B11904.104;39439 B11904.126;39621 B11904.106;39130 B11904.127;40913 B11904.108;41188 B11904.128;41279 B11904.110;40394 B11904.129;41502 B11904.112;41694 B11904.130;41799 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09813 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-100045) 4194304, degreeTerms% "09813 1;09817 -1;19532 -1;20278 -1;21102 -1;21189 -1;28315 -1;28779 -1;31409 -1;31543 -1;32156 -1;32371 -1;33337 -1;33586 -1;38448 -1;38535 -1;39191 -1;39348 -1;29118 -1;29824 -1;33377 -1;33666 -1;37272 -1;37408 -1;39439 -1;39621 -1;40956 -1;41007 -1;41188 -1;41279 -1;41549 -1;41598 -1;41694 -1;41799 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09817 B11904.82;19532 B11904.131;20278 B11904.85;21102 B11904.116;21189 B11904.86;28315 B11904.132;28779 B11904.89;31409 B11904.118;31543 B11904.90;32156 B11904.133;32371 B11904.93;33337 B11904.120;33586 B11904.94;38448 B11904.134;38535 B11904.97;39191 B11904.122;39348 B11904.98;29118 B11904.135;29824 B11904.101;33377 B11904.124;33666 B11904.102;37272 B11904.136;37408 B11904.105;39439 B11904.126;39621 B11904.106;40956 B11904.137;41007 B11904.109;41188 B11904.128;41279 B11904.110;41549 B11904.138;41598 B11904.113;41694 B11904.130;41799 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09813 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1973849) 67108864, degreeTerms% "09813 1;09816 -1;22258 -1;24942 -1;27731 -1;28712 -1;28315 -1;28779 -1;31409 -1;31543 -1;23714 -1;32749 -1;33202 -1;37129 -1;38448 -1;38535 -1;39191 -1;39348 -1;28705 -1;34977 -1;38497 -1;38614 -1;37272 -1;37408 -1;39439 -1;39621 -1;33562 -1;39314 -1;40394 -1;41502 -1;41549 -1;41598 -1;41694 -1;41799 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09816 B11904.82;22258 B11904.139;24942 B11904.87;27731 B11904.117;28712 B11904.88;28315 B11904.132;28779 B11904.89;31409 B11904.118;31543 B11904.90;23714 B11904.140;32749 B11904.95;33202 B11904.121;37129 B11904.96;38448 B11904.134;38535 B11904.97;39191 B11904.122;39348 B11904.98;28705 B11904.141;34977 B11904.103;38497 B11904.125;38614 B11904.104;37272 B11904.136;37408 B11904.105;39439 B11904.126;39621 B11904.106;33562 B11904.142;39314 B11904.111;40394 B11904.129;41502 B11904.112;41549 B11904.138;41598 B11904.113;41694 B11904.130;41799 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09813 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (190797) 33554432, degreeTerms% "09813 1;09815 -1;22715 -1;27556 -1;27817 -1;29755 -1;32156 -1;32371 -1;33337 -1;33586 -1;23714 -1;32749 -1;33202 -1;37129 -1;38448 -1;38535 -1;39191 -1;39348 -1;31381 -1;38803 -1;39130 -1;40913 -1;40956 -1;41007 -1;41188 -1;41279 -1;33562 -1;39314 -1;40394 -1;41502 -1;41549 -1;41598 -1;41694 -1;41799 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09815 B11904.82;22715 B11904.143;27556 B11904.91;27817 B11904.119;29755 B11904.92;32156 B11904.133;32371 B11904.93;33337 B11904.120;33586 B11904.94;23714 B11904.140;32749 B11904.95;33202 B11904.121;37129 B11904.96;38448 B11904.134;38535 B11904.97;39191 B11904.122;39348 B11904.98;31381 B11904.144;38803 B11904.107;39130 B11904.127;40913 B11904.108;40956 B11904.137;41007 B11904.109;41188 B11904.128;41279 B11904.110;33562 B11904.142;39314 B11904.111;40394 B11904.129;41502 B11904.112;41549 B11904.138;41598 B11904.113;41694 B11904.130;41799 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09813 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-65317) 4194304, degreeTerms% "09813 1;09814 -1;26013 -1;27655 -1;32213 -1;32421 -1;29118 -1;29824 -1;33377 -1;33666 -1;28705 -1;34977 -1;38497 -1;38614 -1;37272 -1;37408 -1;39439 -1;39621 -1;31381 -1;38803 -1;39130 -1;40913 -1;40956 -1;41007 -1;41188 -1;41279 -1;33562 -1;39314 -1;40394 -1;41502 -1;41549 -1;41598 -1;41694 -1;41799 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09814 B11904.82;26013 B11904.145;27655 B11904.99;32213 B11904.123;32421 B11904.100;29118 B11904.135;29824 B11904.101;33377 B11904.124;33666 B11904.102;28705 B11904.141;34977 B11904.103;38497 B11904.125;38614 B11904.104;37272 B11904.136;37408 B11904.105;39439 B11904.126;39621 B11904.106;31381 B11904.144;38803 B11904.107;39130 B11904.127;40913 B11904.108;40956 B11904.137;41007 B11904.109;41188 B11904.128;41279 B11904.110;33562 B11904.142;39314 B11904.111;40394 B11904.129;41502 B11904.112;41549 B11904.138;41598 B11904.113;41694 B11904.130;41799 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09820 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2151109) 67108864, degreeTerms% "09820 1;09826 -1;18301 -1;20239 -1;20277 -1;21190 -1;24943 -1;28713 -1;28778 -1;31544 -1;27567 -1;29758 -1;32373 -1;33588 -1;32765 -1;37131 -1;38536 -1;39349 -1;27637 -1;32419 -1;29821 -1;33664 -1;34971 -1;38613 -1;37407 -1;39620 -1;38824 -1;40915 -1;41006 -1;41280 -1;39332 -1;41503 -1;41597 -1;41800 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09826 B11904.82;18301 B11904.83;20239 B11904.84;20277 B11904.85;21190 B11904.86;24943 B11904.87;28713 B11904.88;28778 B11904.89;31544 B11904.90;27567 B11904.91;29758 B11904.92;32373 B11904.93;33588 B11904.94;32765 B11904.95;37131 B11904.96;38536 B11904.97;39349 B11904.98;27637 B11904.99;32419 B11904.100;29821 B11904.101;33664 B11904.102;34971 B11904.103;38613 B11904.104;37407 B11904.146;39620 B11904.106;38824 B11904.107;40915 B11904.108;41006 B11904.109;41280 B11904.110;39332 B11904.111;41503 B11904.112;41597 B11904.113;41800 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09820 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1792313) 67108864, degreeTerms% "09820 1;09825 -1;19059 -1;20239 -1;21103 -1;21190 -1;27732 -1;28713 -1;31410 -1;31544 -1;27821 -1;29758 -1;33339 -1;33588 -1;33220 -1;37131 -1;39192 -1;39349 -1;32211 -1;32419 -1;33375 -1;33664 -1;38496 -1;38613 -1;39438 -1;39620 -1;39181 -1;40915 -1;41189 -1;41280 -1;40407 -1;41503 -1;41695 -1;41800 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09825 B11904.82;19059 B11904.115;20239 B11904.84;21103 B11904.116;21190 B11904.86;27732 B11904.117;28713 B11904.88;31410 B11904.118;31544 B11904.90;27821 B11904.119;29758 B11904.92;33339 B11904.120;33588 B11904.94;33220 B11904.121;37131 B11904.96;39192 B11904.122;39349 B11904.98;32211 B11904.123;32419 B11904.100;33375 B11904.124;33664 B11904.102;38496 B11904.125;38613 B11904.104;39438 B11904.126;39620 B11904.106;39181 B11904.127;40915 B11904.108;41189 B11904.128;41280 B11904.110;40407 B11904.129;41503 B11904.112;41695 B11904.130;41800 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09820 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2780405) 67108864, degreeTerms% "09820 1;09824 -1;19531 -1;20277 -1;21103 -1;21190 -1;28314 -1;28778 -1;31410 -1;31544 -1;32158 -1;32373 -1;33339 -1;33588 -1;38449 -1;38536 -1;39192 -1;39349 -1;29110 -1;29821 -1;33375 -1;33664 -1;37262 -1;37407 -1;39438 -1;39620 -1;40955 -1;41006 -1;41189 -1;41280 -1;41548 -1;41597 -1;41695 -1;41800 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09824 B11904.82;19531 B11904.131;20277 B11904.85;21103 B11904.116;21190 B11904.86;28314 B11904.132;28778 B11904.89;31410 B11904.118;31544 B11904.90;32158 B11904.133;32373 B11904.93;33339 B11904.120;33588 B11904.94;38449 B11904.134;38536 B11904.97;39192 B11904.122;39349 B11904.98;29110 B11904.135;29821 B11904.101;33375 B11904.124;33664 B11904.102;37262 B11904.136;37407 B11904.146;39438 B11904.126;39620 B11904.106;40955 B11904.137;41006 B11904.109;41189 B11904.128;41280 B11904.110;41548 B11904.138;41597 B11904.113;41695 B11904.130;41800 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09820 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3024615) 67108864, degreeTerms% "09820 1;09823 -1;22266 -1;24943 -1;27732 -1;28713 -1;28314 -1;28778 -1;31410 -1;31544 -1;23723 -1;32765 -1;33220 -1;37131 -1;38449 -1;38536 -1;39192 -1;39349 -1;28693 -1;34971 -1;38496 -1;38613 -1;37262 -1;37407 -1;39438 -1;39620 -1;33577 -1;39332 -1;40407 -1;41503 -1;41548 -1;41597 -1;41695 -1;41800 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09823 B11904.82;22266 B11904.139;24943 B11904.87;27732 B11904.117;28713 B11904.88;28314 B11904.132;28778 B11904.89;31410 B11904.118;31544 B11904.90;23723 B11904.140;32765 B11904.95;33220 B11904.121;37131 B11904.96;38449 B11904.134;38536 B11904.97;39192 B11904.122;39349 B11904.98;28693 B11904.141;34971 B11904.103;38496 B11904.125;38613 B11904.104;37262 B11904.136;37407 B11904.146;39438 B11904.126;39620 B11904.106;33577 B11904.142;39332 B11904.111;40407 B11904.129;41503 B11904.112;41548 B11904.138;41597 B11904.113;41695 B11904.130;41800 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09820 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-171713) 8388608, degreeTerms% "09820 1;09822 -1;22749 -1;27567 -1;27821 -1;29758 -1;32158 -1;32373 -1;33339 -1;33588 -1;23723 -1;32765 -1;33220 -1;37131 -1;38449 -1;38536 -1;39192 -1;39349 -1;31397 -1;38824 -1;39181 -1;40915 -1;40955 -1;41006 -1;41189 -1;41280 -1;33577 -1;39332 -1;40407 -1;41503 -1;41548 -1;41597 -1;41695 -1;41800 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09822 B11904.82;22749 B11904.143;27567 B11904.91;27821 B11904.119;29758 B11904.92;32158 B11904.133;32373 B11904.93;33339 B11904.120;33588 B11904.94;23723 B11904.140;32765 B11904.95;33220 B11904.121;37131 B11904.96;38449 B11904.134;38536 B11904.97;39192 B11904.122;39349 B11904.98;31397 B11904.149;38824 B11904.107;39181 B11904.127;40915 B11904.108;40955 B11904.137;41006 B11904.109;41189 B11904.128;41280 B11904.110;33577 B11904.142;39332 B11904.111;40407 B11904.129;41503 B11904.112;41548 B11904.138;41597 B11904.113;41695 B11904.130;41800 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09820 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1921329) 67108864, degreeTerms% "09820 1;09821 -1;25987 -1;27637 -1;32211 -1;32419 -1;29110 -1;29821 -1;33375 -1;33664 -1;28693 -1;34971 -1;38496 -1;38613 -1;37262 -1;37407 -1;39438 -1;39620 -1;31397 -1;38824 -1;39181 -1;40915 -1;40955 -1;41006 -1;41189 -1;41280 -1;33577 -1;39332 -1;40407 -1;41503 -1;41548 -1;41597 -1;41695 -1;41800 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09821 B11904.82;25987 B11904.145;27637 B11904.99;32211 B11904.123;32419 B11904.100;29110 B11904.135;29821 B11904.101;33375 B11904.124;33664 B11904.102;28693 B11904.141;34971 B11904.103;38496 B11904.125;38613 B11904.104;37262 B11904.136;37407 B11904.146;39438 B11904.126;39620 B11904.106;31397 B11904.149;38824 B11904.107;39181 B11904.127;40915 B11904.108;40955 B11904.137;41006 B11904.109;41189 B11904.128;41280 B11904.110;33577 B11904.142;39332 B11904.111;40407 B11904.129;41503 B11904.112;41548 B11904.138;41597 B11904.113;41695 B11904.130;41800 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09827 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-8333) 33554432, degreeTerms% "09827 1;09833 -1;18303 -1;20240 -1;20281 -1;21191 -1;24945 -1;28714 -1;28783 -1;31545 -1;27571 -1;29759 -1;32374 -1;33590 -1;32725 -1;37132 -1;38537 -1;39351 -1;27661 -1;32425 -1;29829 -1;33672 -1;34985 -1;38618 -1;37414 -1;39628 -1;38813 -1;40917 -1;41013 -1;41285 -1;39297 -1;41508 -1;41605 -1;41801 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09833 B11904.82;18303 B11904.83;20240 B11904.84;20281 B11904.85;21191 B11904.86;24945 B11904.87;28714 B11904.88;28783 B11904.89;31545 B11904.90;27571 B11904.91;29759 B11904.92;32374 B11904.93;33590 B11904.94;32725 B11904.95;37132 B11904.96;38537 B11904.97;39351 B11904.98;27661 B11904.99;32425 B11904.100;29829 B11904.101;33672 B11904.102;34985 B11904.103;38618 B11904.104;37414 B11904.105;39628 B11904.106;38813 B11904.147;40917 B11904.108;41013 B11904.109;41285 B11904.110;39297 B11904.111;41508 B11904.112;41605 B11904.113;41801 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09827 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-92715) 33554432, degreeTerms% "09827 1;09832 -1;19054 -1;20240 -1;21101 -1;21191 -1;27727 -1;28714 -1;31411 -1;31545 -1;27814 -1;29759 -1;33338 -1;33590 -1;33168 -1;37132 -1;39194 -1;39351 -1;32218 -1;32425 -1;33383 -1;33672 -1;38501 -1;38618 -1;39446 -1;39628 -1;39157 -1;40917 -1;41194 -1;41285 -1;40371 -1;41508 -1;41696 -1;41801 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09832 B11904.82;19054 B11904.115;20240 B11904.84;21101 B11904.150;21191 B11904.86;27727 B11904.117;28714 B11904.88;31411 B11904.118;31545 B11904.90;27814 B11904.119;29759 B11904.92;33338 B11904.151;33590 B11904.94;33168 B11904.121;37132 B11904.96;39194 B11904.122;39351 B11904.98;32218 B11904.123;32425 B11904.100;33383 B11904.124;33672 B11904.102;38501 B11904.125;38618 B11904.104;39446 B11904.126;39628 B11904.106;39157 B11904.127;40917 B11904.108;41194 B11904.128;41285 B11904.110;40371 B11904.129;41508 B11904.112;41696 B11904.130;41801 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09827 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (243987) 67108864, degreeTerms% "09827 1;09831 -1;19533 -1;20281 -1;21101 -1;21191 -1;28319 -1;28783 -1;31411 -1;31545 -1;32159 -1;32374 -1;33338 -1;33590 -1;38450 -1;38537 -1;39194 -1;39351 -1;29121 -1;29829 -1;33383 -1;33672 -1;37277 -1;37414 -1;39446 -1;39628 -1;40960 -1;41013 -1;41194 -1;41285 -1;41556 -1;41605 -1;41696 -1;41801 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09831 B11904.82;19533 B11904.131;20281 B11904.85;21101 B11904.150;21191 B11904.86;28319 B11904.132;28783 B11904.89;31411 B11904.118;31545 B11904.90;32159 B11904.133;32374 B11904.93;33338 B11904.151;33590 B11904.94;38450 B11904.134;38537 B11904.97;39194 B11904.122;39351 B11904.98;29121 B11904.135;29829 B11904.101;33383 B11904.124;33672 B11904.102;37277 B11904.136;37414 B11904.105;39446 B11904.126;39628 B11904.106;40960 B11904.148;41013 B11904.109;41194 B11904.128;41285 B11904.110;41556 B11904.138;41605 B11904.113;41696 B11904.130;41801 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09827 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-135759) 16777216, degreeTerms% "09827 1;09830 -1;22240 -1;24945 -1;27727 -1;28714 -1;28319 -1;28783 -1;31411 -1;31545 -1;23701 -1;32725 -1;33168 -1;37132 -1;38450 -1;38537 -1;39194 -1;39351 -1;28672 -1;34985 -1;38501 -1;38618 -1;37277 -1;37414 -1;39446 -1;39628 -1;33538 -1;39297 -1;40371 -1;41508 -1;41556 -1;41605 -1;41696 -1;41801 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09830 B11904.82;22240 B11904.139;24945 B11904.87;27727 B11904.117;28714 B11904.88;28319 B11904.132;28783 B11904.89;31411 B11904.118;31545 B11904.90;23701 B11904.140;32725 B11904.95;33168 B11904.121;37132 B11904.96;38450 B11904.134;38537 B11904.97;39194 B11904.122;39351 B11904.98;28672 B11904.141;34985 B11904.103;38501 B11904.125;38618 B11904.104;37277 B11904.136;37414 B11904.105;39446 B11904.126;39628 B11904.106;33538 B11904.142;39297 B11904.111;40371 B11904.129;41508 B11904.112;41556 B11904.138;41605 B11904.113;41696 B11904.130;41801 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09827 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-88397) 2097152, degreeTerms% "09827 1;09829 -1;22741 -1;27571 -1;27814 -1;29759 -1;32159 -1;32374 -1;33338 -1;33590 -1;23701 -1;32725 -1;33168 -1;37132 -1;38450 -1;38537 -1;39194 -1;39351 -1;31402 -1;38813 -1;39157 -1;40917 -1;40960 -1;41013 -1;41194 -1;41285 -1;33538 -1;39297 -1;40371 -1;41508 -1;41556 -1;41605 -1;41696 -1;41801 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09829 B11904.82;22741 B11904.143;27571 B11904.91;27814 B11904.119;29759 B11904.92;32159 B11904.133;32374 B11904.93;33338 B11904.151;33590 B11904.94;23701 B11904.140;32725 B11904.95;33168 B11904.121;37132 B11904.96;38450 B11904.134;38537 B11904.97;39194 B11904.122;39351 B11904.98;31402 B11904.144;38813 B11904.147;39157 B11904.127;40917 B11904.108;40960 B11904.148;41013 B11904.109;41194 B11904.128;41285 B11904.110;33538 B11904.142;39297 B11904.111;40371 B11904.129;41508 B11904.112;41556 B11904.138;41605 B11904.113;41696 B11904.130;41801 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows11952
end
end

/- ENReplay.Batches.Degree.B0187 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09827 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (174661) 67108864, degreeTerms% "09827 1;09828 -1;26019 -1;27661 -1;32218 -1;32425 -1;29121 -1;29829 -1;33383 -1;33672 -1;28672 -1;34985 -1;38501 -1;38618 -1;37277 -1;37414 -1;39446 -1;39628 -1;31402 -1;38813 -1;39157 -1;40917 -1;40960 -1;41013 -1;41194 -1;41285 -1;33538 -1;39297 -1;40371 -1;41508 -1;41556 -1;41605 -1;41696 -1;41801 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09828 B11904.82;26019 B11904.145;27661 B11904.99;32218 B11904.123;32425 B11904.100;29121 B11904.135;29829 B11904.101;33383 B11904.124;33672 B11904.102;28672 B11904.141;34985 B11904.103;38501 B11904.125;38618 B11904.104;37277 B11904.136;37414 B11904.105;39446 B11904.126;39628 B11904.106;31402 B11904.144;38813 B11904.147;39157 B11904.127;40917 B11904.108;40960 B11904.148;41013 B11904.109;41194 B11904.128;41285 B11904.110;33538 B11904.142;39297 B11904.111;40371 B11904.129;41508 B11904.112;41556 B11904.138;41605 B11904.113;41696 B11904.130;41801 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-915259) 67108864, degreeTerms% "09834 1;09840 -1;18304 -1;20241 -1;20282 -1;21192 -1;24948 -1;28716 -1;28784 -1;31546 -1;27572 -1;29761 -1;32375 -1;33591 -1;32767 -1;37134 -1;38538 -1;39352 -1;27657 -1;32424 -1;29828 -1;33671 -1;34987 -1;38619 -1;37415 -1;39629 -1;38828 -1;40918 -1;41014 -1;41286 -1;39341 -1;41509 -1;41606 -1;41802 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09840 B11904.82;18304 B11904.83;20241 B11904.84;20282 B11904.85;21192 B11904.86;24948 B11904.87;28716 B11904.88;28784 B11904.89;31546 B11904.90;27572 B11904.91;29761 B11904.92;32375 B11904.93;33591 B11904.94;32767 B11904.95;37134 B11904.96;38538 B11904.97;39352 B11904.98;27657 B11904.99;32424 B11904.100;29828 B11904.101;33671 B11904.102;34987 B11904.103;38619 B11904.104;37415 B11904.105;39629 B11904.106;38828 B11904.107;40918 B11904.108;41014 B11904.109;41286 B11904.110;39341 B11904.111;41509 B11904.112;41606 B11904.113;41802 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-76631) 4194304, degreeTerms% "09834 1;09839 -1;19055 -1;20241 -1;21103 -1;21192 -1;27729 -1;28716 -1;31413 -1;31546 -1;27815 -1;29761 -1;33339 -1;33591 -1;33218 -1;37134 -1;39195 -1;39352 -1;32216 -1;32424 -1;33382 -1;33671 -1;38502 -1;38619 -1;39447 -1;39629 -1;39175 -1;40918 -1;41195 -1;41286 -1;40403 -1;41509 -1;41697 -1;41802 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09839 B11904.82;19055 B11904.115;20241 B11904.84;21103 B11904.150;21192 B11904.86;27729 B11904.117;28716 B11904.88;31413 B11904.118;31546 B11904.90;27815 B11904.119;29761 B11904.92;33339 B11904.151;33591 B11904.94;33218 B11904.121;37134 B11904.96;39195 B11904.122;39352 B11904.98;32216 B11904.123;32424 B11904.100;33382 B11904.124;33671 B11904.102;38502 B11904.125;38619 B11904.104;39447 B11904.126;39629 B11904.106;39175 B11904.127;40918 B11904.108;41195 B11904.128;41286 B11904.110;40403 B11904.129;41509 B11904.112;41697 B11904.130;41802 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-403425) 67108864, degreeTerms% "09834 1;09838 -1;19534 -1;20282 -1;21103 -1;21192 -1;28320 -1;28784 -1;31413 -1;31546 -1;32160 -1;32375 -1;33339 -1;33591 -1;38451 -1;38538 -1;39195 -1;39352 -1;29119 -1;29828 -1;33382 -1;33671 -1;37279 -1;37415 -1;39447 -1;39629 -1;40960 -1;41014 -1;41195 -1;41286 -1;41557 -1;41606 -1;41697 -1;41802 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09838 B11904.82;19534 B11904.131;20282 B11904.85;21103 B11904.150;21192 B11904.86;28320 B11904.132;28784 B11904.89;31413 B11904.118;31546 B11904.90;32160 B11904.133;32375 B11904.93;33339 B11904.151;33591 B11904.94;38451 B11904.134;38538 B11904.97;39195 B11904.122;39352 B11904.98;29119 B11904.135;29828 B11904.101;33382 B11904.124;33671 B11904.102;37279 B11904.136;37415 B11904.105;39447 B11904.126;39629 B11904.106;40960 B11904.137;41014 B11904.109;41195 B11904.128;41286 B11904.110;41557 B11904.138;41606 B11904.113;41697 B11904.130;41802 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-489445) 33554432, degreeTerms% "09834 1;09837 -1;22267 -1;24948 -1;27729 -1;28716 -1;28320 -1;28784 -1;31413 -1;31546 -1;23724 -1;32767 -1;33218 -1;37134 -1;38451 -1;38538 -1;39195 -1;39352 -1;28698 -1;34987 -1;38502 -1;38619 -1;37279 -1;37415 -1;39447 -1;39629 -1;33580 -1;39341 -1;40403 -1;41509 -1;41557 -1;41606 -1;41697 -1;41802 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09837 B11904.82;22267 B11904.139;24948 B11904.87;27729 B11904.117;28716 B11904.88;28320 B11904.132;28784 B11904.89;31413 B11904.118;31546 B11904.90;23724 B11904.140;32767 B11904.95;33218 B11904.121;37134 B11904.96;38451 B11904.134;38538 B11904.97;39195 B11904.122;39352 B11904.98;28698 B11904.141;34987 B11904.103;38502 B11904.125;38619 B11904.104;37279 B11904.136;37415 B11904.105;39447 B11904.126;39629 B11904.106;33580 B11904.142;39341 B11904.111;40403 B11904.129;41509 B11904.112;41557 B11904.138;41606 B11904.113;41697 B11904.130;41802 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1060099) 67108864, degreeTerms% "09834 1;09836 -1;22750 -1;27572 -1;27815 -1;29761 -1;32160 -1;32375 -1;33339 -1;33591 -1;23724 -1;32767 -1;33218 -1;37134 -1;38451 -1;38538 -1;39195 -1;39352 -1;31402 -1;38828 -1;39175 -1;40918 -1;40960 -1;41014 -1;41195 -1;41286 -1;33580 -1;39341 -1;40403 -1;41509 -1;41557 -1;41606 -1;41697 -1;41802 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09836 B11904.82;22750 B11904.143;27572 B11904.91;27815 B11904.119;29761 B11904.92;32160 B11904.133;32375 B11904.93;33339 B11904.151;33591 B11904.94;23724 B11904.140;32767 B11904.95;33218 B11904.121;37134 B11904.96;38451 B11904.134;38538 B11904.97;39195 B11904.122;39352 B11904.98;31402 B11904.149;38828 B11904.107;39175 B11904.127;40918 B11904.108;40960 B11904.137;41014 B11904.109;41195 B11904.128;41286 B11904.110;33580 B11904.142;39341 B11904.111;40403 B11904.129;41509 B11904.112;41557 B11904.138;41606 B11904.113;41697 B11904.130;41802 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-706559) 33554432, degreeTerms% "09834 1;09835 -1;25995 -1;27657 -1;32216 -1;32424 -1;29119 -1;29828 -1;33382 -1;33671 -1;28698 -1;34987 -1;38502 -1;38619 -1;37279 -1;37415 -1;39447 -1;39629 -1;31402 -1;38828 -1;39175 -1;40918 -1;40960 -1;41014 -1;41195 -1;41286 -1;33580 -1;39341 -1;40403 -1;41509 -1;41557 -1;41606 -1;41697 -1;41802 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09835 B11904.82;25995 B11904.145;27657 B11904.99;32216 B11904.123;32424 B11904.100;29119 B11904.135;29828 B11904.101;33382 B11904.124;33671 B11904.102;28698 B11904.141;34987 B11904.103;38502 B11904.125;38619 B11904.104;37279 B11904.136;37415 B11904.105;39447 B11904.126;39629 B11904.106;31402 B11904.149;38828 B11904.107;39175 B11904.127;40918 B11904.108;40960 B11904.137;41014 B11904.109;41195 B11904.128;41286 B11904.110;33580 B11904.142;39341 B11904.111;40403 B11904.129;41509 B11904.112;41557 B11904.138;41606 B11904.113;41697 B11904.130;41802 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-142857) 16777216, degreeTerms% "09841 1;09847 -1;18305 -1;20242 -1;20279 -1;21193 -1;24946 -1;28717 -1;28780 -1;31547 -1;27573 -1;29764 -1;32377 -1;33594 -1;32742 -1;37136 -1;38542 -1;39356 -1;27659 -1;32422 -1;29826 -1;33668 -1;34984 -1;38615 -1;37410 -1;39623 -1;38820 -1;40922 -1;41011 -1;41287 -1;39306 -1;41510 -1;41603 -1;41803 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09847 B11904.82;18305 B11904.83;20242 B11904.84;20279 B11904.85;21193 B11904.86;24946 B11904.87;28717 B11904.88;28780 B11904.89;31547 B11904.90;27573 B11904.91;29764 B11904.92;32377 B11904.93;33594 B11904.94;32742 B11904.95;37136 B11904.96;38542 B11904.97;39356 B11904.98;27659 B11904.99;32422 B11904.100;29826 B11904.101;33668 B11904.102;34984 B11904.103;38615 B11904.104;37410 B11904.105;39623 B11904.106;38820 B11904.147;40922 B11904.108;41011 B11904.109;41287 B11904.110;39306 B11904.111;41510 B11904.112;41603 B11904.113;41803 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1050559) 67108864, degreeTerms% "09841 1;09846 -1;19060 -1;20242 -1;21104 -1;21193 -1;27733 -1;28717 -1;31414 -1;31547 -1;27822 -1;29764 -1;33341 -1;33594 -1;33195 -1;37136 -1;39199 -1;39356 -1;32214 -1;32422 -1;33379 -1;33668 -1;38498 -1;38615 -1;39441 -1;39623 -1;39170 -1;40922 -1;41196 -1;41287 -1;40388 -1;41510 -1;41698 -1;41803 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09846 B11904.82;19060 B11904.115;20242 B11904.84;21104 B11904.116;21193 B11904.86;27733 B11904.117;28717 B11904.88;31414 B11904.118;31547 B11904.90;27822 B11904.119;29764 B11904.92;33341 B11904.120;33594 B11904.94;33195 B11904.121;37136 B11904.96;39199 B11904.122;39356 B11904.98;32214 B11904.123;32422 B11904.100;33379 B11904.124;33668 B11904.102;38498 B11904.125;38615 B11904.104;39441 B11904.126;39623 B11904.106;39170 B11904.127;40922 B11904.108;41196 B11904.128;41287 B11904.110;40388 B11904.129;41510 B11904.112;41698 B11904.130;41803 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1248377) 33554432, degreeTerms% "09841 1;09845 -1;19508 -1;20279 -1;21104 -1;21193 -1;28316 -1;28780 -1;31414 -1;31547 -1;32163 -1;32377 -1;33341 -1;33594 -1;38453 -1;38542 -1;39199 -1;39356 -1;29086 -1;29826 -1;33379 -1;33668 -1;37273 -1;37410 -1;39441 -1;39623 -1;40958 -1;41011 -1;41196 -1;41287 -1;41554 -1;41603 -1;41698 -1;41803 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09845 B11904.82;19508 B11904.131;20279 B11904.85;21104 B11904.116;21193 B11904.86;28316 B11904.132;28780 B11904.89;31414 B11904.118;31547 B11904.90;32163 B11904.133;32377 B11904.93;33341 B11904.120;33594 B11904.94;38453 B11904.134;38542 B11904.97;39199 B11904.122;39356 B11904.98;29086 B11904.135;29826 B11904.101;33379 B11904.124;33668 B11904.102;37273 B11904.136;37410 B11904.105;39441 B11904.126;39623 B11904.106;40958 B11904.137;41011 B11904.109;41196 B11904.128;41287 B11904.110;41554 B11904.138;41603 B11904.113;41698 B11904.130;41803 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-631027) 33554432, degreeTerms% "09841 1;09844 -1;22247 -1;24946 -1;27733 -1;28717 -1;28316 -1;28780 -1;31414 -1;31547 -1;23709 -1;32742 -1;33195 -1;37136 -1;38453 -1;38542 -1;39199 -1;39356 -1;28680 -1;34984 -1;38498 -1;38615 -1;37273 -1;37410 -1;39441 -1;39623 -1;33555 -1;39306 -1;40388 -1;41510 -1;41554 -1;41603 -1;41698 -1;41803 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09844 B11904.82;22247 B11904.139;24946 B11904.87;27733 B11904.117;28717 B11904.88;28316 B11904.132;28780 B11904.89;31414 B11904.118;31547 B11904.90;23709 B11904.140;32742 B11904.95;33195 B11904.121;37136 B11904.96;38453 B11904.134;38542 B11904.97;39199 B11904.122;39356 B11904.98;28680 B11904.141;34984 B11904.103;38498 B11904.125;38615 B11904.104;37273 B11904.136;37410 B11904.105;39441 B11904.126;39623 B11904.106;33555 B11904.142;39306 B11904.111;40388 B11904.129;41510 B11904.112;41554 B11904.138;41603 B11904.113;41698 B11904.130;41803 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-660159) 33554432, degreeTerms% "09841 1;09843 -1;22745 -1;27573 -1;27822 -1;29764 -1;32163 -1;32377 -1;33341 -1;33594 -1;23709 -1;32742 -1;33195 -1;37136 -1;38453 -1;38542 -1;39199 -1;39356 -1;31405 -1;38820 -1;39170 -1;40922 -1;40958 -1;41011 -1;41196 -1;41287 -1;33555 -1;39306 -1;40388 -1;41510 -1;41554 -1;41603 -1;41698 -1;41803 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09843 B11904.82;22745 B11904.143;27573 B11904.91;27822 B11904.119;29764 B11904.92;32163 B11904.133;32377 B11904.93;33341 B11904.120;33594 B11904.94;23709 B11904.140;32742 B11904.95;33195 B11904.121;37136 B11904.96;38453 B11904.134;38542 B11904.97;39199 B11904.122;39356 B11904.98;31405 B11904.144;38820 B11904.147;39170 B11904.127;40922 B11904.108;40958 B11904.137;41011 B11904.109;41196 B11904.128;41287 B11904.110;33555 B11904.142;39306 B11904.111;40388 B11904.129;41510 B11904.112;41554 B11904.138;41603 B11904.113;41698 B11904.130;41803 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1016211) 67108864, degreeTerms% "09841 1;09842 -1;26018 -1;27659 -1;32214 -1;32422 -1;29086 -1;29826 -1;33379 -1;33668 -1;28680 -1;34984 -1;38498 -1;38615 -1;37273 -1;37410 -1;39441 -1;39623 -1;31405 -1;38820 -1;39170 -1;40922 -1;40958 -1;41011 -1;41196 -1;41287 -1;33555 -1;39306 -1;40388 -1;41510 -1;41554 -1;41603 -1;41698 -1;41803 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09842 B11904.82;26018 B11904.145;27659 B11904.99;32214 B11904.123;32422 B11904.100;29086 B11904.135;29826 B11904.101;33379 B11904.124;33668 B11904.102;28680 B11904.141;34984 B11904.103;38498 B11904.125;38615 B11904.104;37273 B11904.136;37410 B11904.105;39441 B11904.126;39623 B11904.106;31405 B11904.144;38820 B11904.147;39170 B11904.127;40922 B11904.108;40958 B11904.137;41011 B11904.109;41196 B11904.128;41287 B11904.110;33555 B11904.142;39306 B11904.111;40388 B11904.129;41510 B11904.112;41554 B11904.138;41603 B11904.113;41698 B11904.130;41803 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-101) 131072, degreeTerms% "09848 1;09854 -1;18306 -1;20243 -1;20280 -1;21194 -1;24949 -1;28718 -1;28782 -1;31548 -1;27569 -1;29762 -1;32376 -1;33593 -1;32760 -1;37138 -1;38543 -1;39357 -1;27660 -1;32423 -1;29827 -1;33669 -1;34989 -1;38616 -1;37411 -1;39624 -1;38819 -1;40921 -1;41012 -1;41288 -1;39327 -1;41511 -1;41604 -1;41804 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09854 B11904.82;18306 B11904.83;20243 B11904.84;20280 B11904.85;21194 B11904.86;24949 B11904.87;28718 B11904.88;28782 B11904.89;31548 B11904.90;27569 B11904.91;29762 B11904.92;32376 B11904.93;33593 B11904.94;32760 B11904.95;37138 B11904.96;38543 B11904.97;39357 B11904.98;27660 B11904.99;32423 B11904.100;29827 B11904.101;33669 B11904.102;34989 B11904.103;38616 B11904.104;37411 B11904.105;39624 B11904.106;38819 B11904.107;40921 B11904.108;41012 B11904.109;41288 B11904.110;39327 B11904.111;41511 B11904.112;41604 B11904.113;41804 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (220495) 33554432, degreeTerms% "09848 1;09853 -1;19061 -1;20243 -1;21105 -1;21194 -1;27735 -1;28718 -1;31416 -1;31548 -1;27818 -1;29762 -1;33340 -1;33593 -1;33213 -1;37138 -1;39200 -1;39357 -1;32215 -1;32423 -1;33380 -1;33669 -1;38499 -1;38616 -1;39442 -1;39624 -1;39149 -1;40921 -1;41197 -1;41288 -1;40400 -1;41511 -1;41699 -1;41804 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09853 B11904.82;19061 B11904.115;20243 B11904.84;21105 B11904.150;21194 B11904.86;27735 B11904.117;28718 B11904.88;31416 B11904.118;31548 B11904.90;27818 B11904.119;29762 B11904.92;33340 B11904.151;33593 B11904.94;33213 B11904.121;37138 B11904.96;39200 B11904.122;39357 B11904.98;32215 B11904.123;32423 B11904.100;33380 B11904.124;33669 B11904.102;38499 B11904.125;38616 B11904.104;39442 B11904.126;39624 B11904.106;39149 B11904.127;40921 B11904.108;41197 B11904.128;41288 B11904.110;40400 B11904.129;41511 B11904.112;41699 B11904.130;41804 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-572151) 33554432, degreeTerms% "09848 1;09852 -1;19516 -1;20280 -1;21105 -1;21194 -1;28318 -1;28782 -1;31416 -1;31548 -1;32161 -1;32376 -1;33340 -1;33593 -1;38454 -1;38543 -1;39200 -1;39357 -1;29103 -1;29827 -1;33380 -1;33669 -1;37275 -1;37411 -1;39442 -1;39624 -1;40959 -1;41012 -1;41197 -1;41288 -1;41555 -1;41604 -1;41699 -1;41804 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09852 B11904.82;19516 B11904.131;20280 B11904.85;21105 B11904.150;21194 B11904.86;28318 B11904.132;28782 B11904.89;31416 B11904.118;31548 B11904.90;32161 B11904.133;32376 B11904.93;33340 B11904.151;33593 B11904.94;38454 B11904.134;38543 B11904.97;39200 B11904.122;39357 B11904.98;29103 B11904.135;29827 B11904.101;33380 B11904.124;33669 B11904.102;37275 B11904.136;37411 B11904.105;39442 B11904.126;39624 B11904.106;40959 B11904.137;41012 B11904.109;41197 B11904.128;41288 B11904.110;41555 B11904.138;41604 B11904.113;41699 B11904.130;41804 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows11968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (81357) 33554432, degreeTerms% "09848 1;09851 -1;22262 -1;24949 -1;27735 -1;28718 -1;28318 -1;28782 -1;31416 -1;31548 -1;23719 -1;32760 -1;33213 -1;37138 -1;38454 -1;38543 -1;39200 -1;39357 -1;28707 -1;34989 -1;38499 -1;38616 -1;37275 -1;37411 -1;39442 -1;39624 -1;33573 -1;39327 -1;40400 -1;41511 -1;41555 -1;41604 -1;41699 -1;41804 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09851 B11904.82;22262 B11904.139;24949 B11904.87;27735 B11904.117;28718 B11904.88;28318 B11904.132;28782 B11904.89;31416 B11904.118;31548 B11904.90;23719 B11904.140;32760 B11904.95;33213 B11904.121;37138 B11904.96;38454 B11904.134;38543 B11904.97;39200 B11904.122;39357 B11904.98;28707 B11904.141;34989 B11904.103;38499 B11904.125;38616 B11904.104;37275 B11904.136;37411 B11904.105;39442 B11904.126;39624 B11904.106;33573 B11904.142;39327 B11904.111;40400 B11904.129;41511 B11904.112;41555 B11904.138;41604 B11904.113;41699 B11904.130;41804 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-390201) 33554432, degreeTerms% "09848 1;09850 -1;22723 -1;27569 -1;27818 -1;29762 -1;32161 -1;32376 -1;33340 -1;33593 -1;23719 -1;32760 -1;33213 -1;37138 -1;38454 -1;38543 -1;39200 -1;39357 -1;31390 -1;38819 -1;39149 -1;40921 -1;40959 -1;41012 -1;41197 -1;41288 -1;33573 -1;39327 -1;40400 -1;41511 -1;41555 -1;41604 -1;41699 -1;41804 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09850 B11904.82;22723 B11904.143;27569 B11904.91;27818 B11904.119;29762 B11904.92;32161 B11904.133;32376 B11904.93;33340 B11904.151;33593 B11904.94;23719 B11904.140;32760 B11904.95;33213 B11904.121;37138 B11904.96;38454 B11904.134;38543 B11904.97;39200 B11904.122;39357 B11904.98;31390 B11904.149;38819 B11904.107;39149 B11904.127;40921 B11904.108;40959 B11904.137;41012 B11904.109;41197 B11904.128;41288 B11904.110;33573 B11904.142;39327 B11904.111;40400 B11904.129;41511 B11904.112;41555 B11904.138;41604 B11904.113;41699 B11904.130;41804 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-545083) 33554432, degreeTerms% "09848 1;09849 -1;26020 -1;27660 -1;32215 -1;32423 -1;29103 -1;29827 -1;33380 -1;33669 -1;28707 -1;34989 -1;38499 -1;38616 -1;37275 -1;37411 -1;39442 -1;39624 -1;31390 -1;38819 -1;39149 -1;40921 -1;40959 -1;41012 -1;41197 -1;41288 -1;33573 -1;39327 -1;40400 -1;41511 -1;41555 -1;41604 -1;41699 -1;41804 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09849 B11904.82;26020 B11904.145;27660 B11904.99;32215 B11904.123;32423 B11904.100;29103 B11904.135;29827 B11904.101;33380 B11904.124;33669 B11904.102;28707 B11904.141;34989 B11904.103;38499 B11904.125;38616 B11904.104;37275 B11904.136;37411 B11904.105;39442 B11904.126;39624 B11904.106;31390 B11904.149;38819 B11904.107;39149 B11904.127;40921 B11904.108;40959 B11904.137;41012 B11904.109;41197 B11904.128;41288 B11904.110;33573 B11904.142;39327 B11904.111;40400 B11904.129;41511 B11904.112;41555 B11904.138;41604 B11904.113;41699 B11904.130;41804 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (442093) 67108864, degreeTerms% "09855 1;09861 -1;18307 -1;20244 -1;20283 -1;21195 -1;24931 -1;28720 -1;28786 -1;31550 -1;27574 -1;29775 -1;32389 -1;33617 -1;32708 -1;37139 -1;38555 -1;39370 -1;27645 -1;32437 -1;29831 -1;33695 -1;34961 -1;38622 -1;37394 -1;39630 -1;38796 -1;40923 -1;41015 -1;41289 -1;39267 -1;41512 -1;41607 -1;41805 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09861 B11904.82;18307 B11904.83;20244 B11904.84;20283 B11904.85;21195 B11904.86;24931 B11904.87;28720 B11904.88;28786 B11904.89;31550 B11904.90;27574 B11904.91;29775 B11904.92;32389 B11904.93;33617 B11904.94;32708 B11904.95;37139 B11904.96;38555 B11904.97;39370 B11904.98;27645 B11904.99;32437 B11904.100;29831 B11904.152;33695 B11904.102;34961 B11904.103;38622 B11904.104;37394 B11904.146;39630 B11904.106;38796 B11904.147;40923 B11904.153;41015 B11904.109;41289 B11904.110;39267 B11904.111;41512 B11904.112;41607 B11904.113;41805 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (265361) 67108864, degreeTerms% "09855 1;09860 -1;19083 -1;20244 -1;21106 -1;21195 -1;27744 -1;28720 -1;31418 -1;31550 -1;27862 -1;29775 -1;33353 -1;33617 -1;33172 -1;37139 -1;39201 -1;39370 -1;32229 -1;32437 -1;33395 -1;33695 -1;38505 -1;38622 -1;39448 -1;39630 -1;39161 -1;40923 -1;41198 -1;41289 -1;40373 -1;41512 -1;41700 -1;41805 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09860 B11904.82;19083 B11904.115;20244 B11904.84;21106 B11904.116;21195 B11904.86;27744 B11904.117;28720 B11904.88;31418 B11904.118;31550 B11904.90;27862 B11904.119;29775 B11904.92;33353 B11904.120;33617 B11904.94;33172 B11904.121;37139 B11904.96;39201 B11904.122;39370 B11904.98;32229 B11904.123;32437 B11904.100;33395 B11904.124;33695 B11904.102;38505 B11904.125;38622 B11904.104;39448 B11904.126;39630 B11904.106;39161 B11904.127;40923 B11904.153;41198 B11904.128;41289 B11904.110;40373 B11904.129;41512 B11904.112;41700 B11904.130;41805 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-45499) 8388608, degreeTerms% "09855 1;09859 -1;19535 -1;20283 -1;21106 -1;21195 -1;28322 -1;28786 -1;31418 -1;31550 -1;32174 -1;32389 -1;33353 -1;33617 -1;38455 -1;38555 -1;39201 -1;39370 -1;29122 -1;29831 -1;33395 -1;33695 -1;37250 -1;37394 -1;39448 -1;39630 -1;40961 -1;41015 -1;41198 -1;41289 -1;41558 -1;41607 -1;41700 -1;41805 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09859 B11904.82;19535 B11904.131;20283 B11904.85;21106 B11904.116;21195 B11904.86;28322 B11904.132;28786 B11904.89;31418 B11904.118;31550 B11904.90;32174 B11904.133;32389 B11904.93;33353 B11904.120;33617 B11904.94;38455 B11904.134;38555 B11904.97;39201 B11904.122;39370 B11904.98;29122 B11904.135;29831 B11904.152;33395 B11904.124;33695 B11904.102;37250 B11904.136;37394 B11904.146;39448 B11904.126;39630 B11904.106;40961 B11904.148;41015 B11904.109;41198 B11904.128;41289 B11904.110;41558 B11904.138;41607 B11904.113;41700 B11904.130;41805 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (208533) 33554432, degreeTerms% "09855 1;09858 -1;22226 -1;24931 -1;27744 -1;28720 -1;28322 -1;28786 -1;31418 -1;31550 -1;23689 -1;32708 -1;33172 -1;37139 -1;38455 -1;38555 -1;39201 -1;39370 -1;28654 -1;34961 -1;38505 -1;38622 -1;37250 -1;37394 -1;39448 -1;39630 -1;33518 -1;39267 -1;40373 -1;41512 -1;41558 -1;41607 -1;41700 -1;41805 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09858 B11904.82;22226 B11904.139;24931 B11904.87;27744 B11904.117;28720 B11904.88;28322 B11904.132;28786 B11904.89;31418 B11904.118;31550 B11904.90;23689 B11904.140;32708 B11904.95;33172 B11904.121;37139 B11904.96;38455 B11904.134;38555 B11904.97;39201 B11904.122;39370 B11904.98;28654 B11904.141;34961 B11904.103;38505 B11904.125;38622 B11904.104;37250 B11904.136;37394 B11904.146;39448 B11904.126;39630 B11904.106;33518 B11904.142;39267 B11904.111;40373 B11904.129;41512 B11904.112;41558 B11904.138;41607 B11904.113;41700 B11904.130;41805 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-542389) 67108864, degreeTerms% "09855 1;09857 -1;22733 -1;27574 -1;27862 -1;29775 -1;32174 -1;32389 -1;33353 -1;33617 -1;23689 -1;32708 -1;33172 -1;37139 -1;38455 -1;38555 -1;39201 -1;39370 -1;31391 -1;38796 -1;39161 -1;40923 -1;40961 -1;41015 -1;41198 -1;41289 -1;33518 -1;39267 -1;40373 -1;41512 -1;41558 -1;41607 -1;41700 -1;41805 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09857 B11904.82;22733 B11904.143;27574 B11904.91;27862 B11904.119;29775 B11904.92;32174 B11904.133;32389 B11904.93;33353 B11904.120;33617 B11904.94;23689 B11904.140;32708 B11904.95;33172 B11904.121;37139 B11904.96;38455 B11904.134;38555 B11904.97;39201 B11904.122;39370 B11904.98;31391 B11904.144;38796 B11904.147;39161 B11904.127;40923 B11904.153;40961 B11904.148;41015 B11904.109;41198 B11904.128;41289 B11904.110;33518 B11904.142;39267 B11904.111;40373 B11904.129;41512 B11904.112;41558 B11904.138;41607 B11904.113;41700 B11904.130;41805 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-154473) 33554432, degreeTerms% "09855 1;09856 -1;26006 -1;27645 -1;32229 -1;32437 -1;29122 -1;29831 -1;33395 -1;33695 -1;28654 -1;34961 -1;38505 -1;38622 -1;37250 -1;37394 -1;39448 -1;39630 -1;31391 -1;38796 -1;39161 -1;40923 -1;40961 -1;41015 -1;41198 -1;41289 -1;33518 -1;39267 -1;40373 -1;41512 -1;41558 -1;41607 -1;41700 -1;41805 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09856 B11904.82;26006 B11904.145;27645 B11904.99;32229 B11904.123;32437 B11904.100;29122 B11904.135;29831 B11904.152;33395 B11904.124;33695 B11904.102;28654 B11904.141;34961 B11904.103;38505 B11904.125;38622 B11904.104;37250 B11904.136;37394 B11904.146;39448 B11904.126;39630 B11904.106;31391 B11904.144;38796 B11904.147;39161 B11904.127;40923 B11904.153;40961 B11904.148;41015 B11904.109;41198 B11904.128;41289 B11904.110;33518 B11904.142;39267 B11904.111;40373 B11904.129;41512 B11904.112;41558 B11904.138;41607 B11904.113;41700 B11904.130;41805 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (292271) 67108864, degreeTerms% "09862 1;09868 -1;18308 -1;20245 -1;20285 -1;21197 -1;24933 -1;28722 -1;28789 -1;31552 -1;27557 -1;29766 -1;32381 -1;33608 -1;32712 -1;37140 -1;38556 -1;39371 -1;27647 -1;32438 -1;29833 -1;33696 -1;34963 -1;38624 -1;37398 -1;39632 -1;38799 -1;40924 -1;41017 -1;41290 -1;39271 -1;41513 -1;41609 -1;41806 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09868 B11904.82;18308 B11904.83;20245 B11904.84;20285 B11904.85;21197 B11904.86;24933 B11904.87;28722 B11904.88;28789 B11904.89;31552 B11904.90;27557 B11904.91;29766 B11904.92;32381 B11904.93;33608 B11904.94;32712 B11904.95;37140 B11904.96;38556 B11904.97;39371 B11904.98;27647 B11904.99;32438 B11904.100;29833 B11904.152;33696 B11904.102;34963 B11904.103;38624 B11904.104;37398 B11904.146;39632 B11904.106;38799 B11904.147;40924 B11904.108;41017 B11904.109;41290 B11904.110;39271 B11904.111;41513 B11904.112;41609 B11904.113;41806 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (671389) 67108864, degreeTerms% "09862 1;09867 -1;19084 -1;20245 -1;21107 -1;21197 -1;27745 -1;28722 -1;31419 -1;31552 -1;27850 -1;29766 -1;33344 -1;33608 -1;33175 -1;37140 -1;39202 -1;39371 -1;32230 -1;32438 -1;33396 -1;33696 -1;38507 -1;38624 -1;39450 -1;39632 -1;39127 -1;40924 -1;41199 -1;41290 -1;40376 -1;41513 -1;41701 -1;41806 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09867 B11904.82;19084 B11904.115;20245 B11904.84;21107 B11904.116;21197 B11904.86;27745 B11904.117;28722 B11904.88;31419 B11904.118;31552 B11904.90;27850 B11904.119;29766 B11904.92;33344 B11904.120;33608 B11904.94;33175 B11904.121;37140 B11904.96;39202 B11904.122;39371 B11904.98;32230 B11904.123;32438 B11904.100;33396 B11904.124;33696 B11904.102;38507 B11904.125;38624 B11904.104;39450 B11904.126;39632 B11904.106;39127 B11904.127;40924 B11904.108;41199 B11904.128;41290 B11904.110;40376 B11904.129;41513 B11904.112;41701 B11904.130;41806 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-107799) 33554432, degreeTerms% "09862 1;09866 -1;19537 -1;20285 -1;21107 -1;21197 -1;28324 -1;28789 -1;31419 -1;31552 -1;32166 -1;32381 -1;33344 -1;33608 -1;38456 -1;38556 -1;39202 -1;39371 -1;29123 -1;29833 -1;33396 -1;33696 -1;37253 -1;37398 -1;39450 -1;39632 -1;40963 -1;41017 -1;41199 -1;41290 -1;41560 -1;41609 -1;41701 -1;41806 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09866 B11904.82;19537 B11904.131;20285 B11904.85;21107 B11904.116;21197 B11904.86;28324 B11904.132;28789 B11904.89;31419 B11904.118;31552 B11904.90;32166 B11904.133;32381 B11904.93;33344 B11904.120;33608 B11904.94;38456 B11904.134;38556 B11904.97;39202 B11904.122;39371 B11904.98;29123 B11904.135;29833 B11904.152;33396 B11904.124;33696 B11904.102;37253 B11904.136;37398 B11904.146;39450 B11904.126;39632 B11904.106;40963 B11904.148;41017 B11904.109;41199 B11904.128;41290 B11904.110;41560 B11904.138;41609 B11904.113;41701 B11904.130;41806 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-993291) 67108864, degreeTerms% "09862 1;09865 -1;22230 -1;24933 -1;27745 -1;28722 -1;28324 -1;28789 -1;31419 -1;31552 -1;23692 -1;32712 -1;33175 -1;37140 -1;38456 -1;38556 -1;39202 -1;39371 -1;28661 -1;34963 -1;38507 -1;38624 -1;37253 -1;37398 -1;39450 -1;39632 -1;33522 -1;39271 -1;40376 -1;41513 -1;41560 -1;41609 -1;41701 -1;41806 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09865 B11904.82;22230 B11904.139;24933 B11904.87;27745 B11904.117;28722 B11904.88;28324 B11904.132;28789 B11904.89;31419 B11904.118;31552 B11904.90;23692 B11904.140;32712 B11904.95;33175 B11904.121;37140 B11904.96;38456 B11904.134;38556 B11904.97;39202 B11904.122;39371 B11904.98;28661 B11904.141;34963 B11904.103;38507 B11904.125;38624 B11904.104;37253 B11904.136;37398 B11904.146;39450 B11904.126;39632 B11904.106;33522 B11904.142;39271 B11904.111;40376 B11904.129;41513 B11904.112;41560 B11904.138;41609 B11904.113;41701 B11904.130;41806 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2553465) 67108864, degreeTerms% "09862 1;09864 -1;22712 -1;27557 -1;27850 -1;29766 -1;32166 -1;32381 -1;33344 -1;33608 -1;23692 -1;32712 -1;33175 -1;37140 -1;38456 -1;38556 -1;39202 -1;39371 -1;31378 -1;38799 -1;39127 -1;40924 -1;40963 -1;41017 -1;41199 -1;41290 -1;33522 -1;39271 -1;40376 -1;41513 -1;41560 -1;41609 -1;41701 -1;41806 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09864 B11904.82;22712 B11904.143;27557 B11904.91;27850 B11904.119;29766 B11904.92;32166 B11904.133;32381 B11904.93;33344 B11904.120;33608 B11904.94;23692 B11904.140;32712 B11904.95;33175 B11904.121;37140 B11904.96;38456 B11904.134;38556 B11904.97;39202 B11904.122;39371 B11904.98;31378 B11904.144;38799 B11904.147;39127 B11904.127;40924 B11904.108;40963 B11904.148;41017 B11904.109;41199 B11904.128;41290 B11904.110;33522 B11904.142;39271 B11904.111;40376 B11904.129;41513 B11904.112;41560 B11904.138;41609 B11904.113;41701 B11904.130;41806 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1114403) 33554432, degreeTerms% "09862 1;09863 -1;26007 -1;27647 -1;32230 -1;32438 -1;29123 -1;29833 -1;33396 -1;33696 -1;28661 -1;34963 -1;38507 -1;38624 -1;37253 -1;37398 -1;39450 -1;39632 -1;31378 -1;38799 -1;39127 -1;40924 -1;40963 -1;41017 -1;41199 -1;41290 -1;33522 -1;39271 -1;40376 -1;41513 -1;41560 -1;41609 -1;41701 -1;41806 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09863 B11904.82;26007 B11904.145;27647 B11904.99;32230 B11904.123;32438 B11904.100;29123 B11904.135;29833 B11904.152;33396 B11904.124;33696 B11904.102;28661 B11904.141;34963 B11904.103;38507 B11904.125;38624 B11904.104;37253 B11904.136;37398 B11904.146;39450 B11904.126;39632 B11904.106;31378 B11904.144;38799 B11904.147;39127 B11904.127;40924 B11904.108;40963 B11904.148;41017 B11904.109;41199 B11904.128;41290 B11904.110;33522 B11904.142;39271 B11904.111;40376 B11904.129;41513 B11904.112;41560 B11904.138;41609 B11904.113;41701 B11904.130;41806 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (7079) 67108864, degreeTerms% "09869 1;09875 -1;18309 -1;20246 -1;20284 -1;21198 -1;24934 -1;28723 -1;28788 -1;31553 -1;27575 -1;29777 -1;32390 -1;33618 -1;32716 -1;37142 -1;38557 -1;39372 -1;27636 -1;32429 -1;29822 -1;33686 -1;34962 -1;38623 -1;37395 -1;39631 -1;38802 -1;40925 -1;41016 -1;41291 -1;39274 -1;41514 -1;41608 -1;41807 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09875 B11904.82;18309 B11904.83;20246 B11904.84;20284 B11904.85;21198 B11904.86;24934 B11904.87;28723 B11904.88;28788 B11904.89;31553 B11904.90;27575 B11904.91;29777 B11904.92;32390 B11904.93;33618 B11904.94;32716 B11904.95;37142 B11904.96;38557 B11904.97;39372 B11904.98;27636 B11904.99;32429 B11904.100;29822 B11904.152;33686 B11904.102;34962 B11904.103;38623 B11904.104;37395 B11904.146;39631 B11904.106;38802 B11904.147;40925 B11904.153;41016 B11904.109;41291 B11904.110;39274 B11904.111;41514 B11904.112;41608 B11904.113;41807 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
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

end EN.Certificate.ReplayDegreeRows.Rows11984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-352531) 33554432, degreeTerms% "09869 1;09874 -1;19085 -1;20246 -1;21108 -1;21198 -1;27746 -1;28723 -1;31420 -1;31553 -1;27863 -1;29777 -1;33354 -1;33618 -1;33181 -1;37142 -1;39203 -1;39372 -1;32221 -1;32429 -1;33386 -1;33686 -1;38506 -1;38623 -1;39449 -1;39631 -1;39166 -1;40925 -1;41200 -1;41291 -1;40382 -1;41514 -1;41702 -1;41807 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09874 B11904.82;19085 B11904.115;20246 B11904.84;21108 B11904.116;21198 B11904.86;27746 B11904.117;28723 B11904.88;31420 B11904.118;31553 B11904.90;27863 B11904.119;29777 B11904.92;33354 B11904.120;33618 B11904.94;33181 B11904.121;37142 B11904.96;39203 B11904.122;39372 B11904.98;32221 B11904.123;32429 B11904.100;33386 B11904.124;33686 B11904.102;38506 B11904.125;38623 B11904.104;39449 B11904.126;39631 B11904.106;39166 B11904.127;40925 B11904.153;41200 B11904.128;41291 B11904.110;40382 B11904.129;41514 B11904.112;41702 B11904.130;41807 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-350209) 16777216, degreeTerms% "09869 1;09873 -1;19536 -1;20284 -1;21108 -1;21198 -1;28323 -1;28788 -1;31420 -1;31553 -1;32175 -1;32390 -1;33354 -1;33618 -1;38457 -1;38557 -1;39203 -1;39372 -1;29111 -1;29822 -1;33386 -1;33686 -1;37251 -1;37395 -1;39449 -1;39631 -1;40962 -1;41016 -1;41200 -1;41291 -1;41559 -1;41608 -1;41702 -1;41807 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09873 B11904.82;19536 B11904.131;20284 B11904.85;21108 B11904.116;21198 B11904.86;28323 B11904.132;28788 B11904.89;31420 B11904.118;31553 B11904.90;32175 B11904.133;32390 B11904.93;33354 B11904.120;33618 B11904.94;38457 B11904.134;38557 B11904.97;39203 B11904.122;39372 B11904.98;29111 B11904.135;29822 B11904.152;33386 B11904.124;33686 B11904.102;37251 B11904.136;37395 B11904.146;39449 B11904.126;39631 B11904.106;40962 B11904.137;41016 B11904.109;41200 B11904.128;41291 B11904.110;41559 B11904.138;41608 B11904.113;41702 B11904.130;41807 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1146193) 33554432, degreeTerms% "09869 1;09872 -1;22233 -1;24934 -1;27746 -1;28723 -1;28323 -1;28788 -1;31420 -1;31553 -1;23695 -1;32716 -1;33181 -1;37142 -1;38457 -1;38557 -1;39203 -1;39372 -1;28658 -1;34962 -1;38506 -1;38623 -1;37251 -1;37395 -1;39449 -1;39631 -1;33525 -1;39274 -1;40382 -1;41514 -1;41559 -1;41608 -1;41702 -1;41807 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09872 B11904.82;22233 B11904.139;24934 B11904.87;27746 B11904.117;28723 B11904.88;28323 B11904.132;28788 B11904.89;31420 B11904.118;31553 B11904.90;23695 B11904.140;32716 B11904.95;33181 B11904.121;37142 B11904.96;38457 B11904.134;38557 B11904.97;39203 B11904.122;39372 B11904.98;28658 B11904.141;34962 B11904.103;38506 B11904.125;38623 B11904.104;37251 B11904.136;37395 B11904.146;39449 B11904.126;39631 B11904.106;33525 B11904.142;39274 B11904.111;40382 B11904.129;41514 B11904.112;41559 B11904.138;41608 B11904.113;41702 B11904.130;41807 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2455621) 67108864, degreeTerms% "09869 1;09871 -1;22737 -1;27575 -1;27863 -1;29777 -1;32175 -1;32390 -1;33354 -1;33618 -1;23695 -1;32716 -1;33181 -1;37142 -1;38457 -1;38557 -1;39203 -1;39372 -1;31394 -1;38802 -1;39166 -1;40925 -1;40962 -1;41016 -1;41200 -1;41291 -1;33525 -1;39274 -1;40382 -1;41514 -1;41559 -1;41608 -1;41702 -1;41807 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09871 B11904.82;22737 B11904.143;27575 B11904.91;27863 B11904.119;29777 B11904.92;32175 B11904.133;32390 B11904.93;33354 B11904.120;33618 B11904.94;23695 B11904.140;32716 B11904.95;33181 B11904.121;37142 B11904.96;38457 B11904.134;38557 B11904.97;39203 B11904.122;39372 B11904.98;31394 B11904.144;38802 B11904.147;39166 B11904.127;40925 B11904.153;40962 B11904.137;41016 B11904.109;41200 B11904.128;41291 B11904.110;33525 B11904.142;39274 B11904.111;40382 B11904.129;41514 B11904.112;41559 B11904.138;41608 B11904.113;41702 B11904.130;41807 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3761363) 67108864, degreeTerms% "09869 1;09870 -1;25985 -1;27636 -1;32221 -1;32429 -1;29111 -1;29822 -1;33386 -1;33686 -1;28658 -1;34962 -1;38506 -1;38623 -1;37251 -1;37395 -1;39449 -1;39631 -1;31394 -1;38802 -1;39166 -1;40925 -1;40962 -1;41016 -1;41200 -1;41291 -1;33525 -1;39274 -1;40382 -1;41514 -1;41559 -1;41608 -1;41702 -1;41807 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09870 B11904.82;25985 B11904.145;27636 B11904.99;32221 B11904.123;32429 B11904.100;29111 B11904.135;29822 B11904.152;33386 B11904.124;33686 B11904.102;28658 B11904.141;34962 B11904.103;38506 B11904.125;38623 B11904.104;37251 B11904.136;37395 B11904.146;39449 B11904.126;39631 B11904.106;31394 B11904.144;38802 B11904.147;39166 B11904.127;40925 B11904.153;40962 B11904.137;41016 B11904.109;41200 B11904.128;41291 B11904.110;33525 B11904.142;39274 B11904.111;40382 B11904.129;41514 B11904.112;41559 B11904.138;41608 B11904.113;41702 B11904.130;41807 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (48369) 33554432, degreeTerms% "09876 1;09882 -1;18311 -1;20247 -1;20288 -1;21199 -1;24936 -1;28724 -1;28793 -1;31554 -1;27579 -1;29778 -1;32391 -1;33620 -1;32709 -1;37143 -1;38558 -1;39374 -1;27653 -1;32442 -1;29839 -1;33702 -1;34966 -1;38628 -1;37403 -1;39639 -1;38797 -1;40929 -1;41023 -1;41296 -1;39269 -1;41518 -1;41615 -1;41808 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09882 B11904.82;18311 B11904.83;20247 B11904.84;20288 B11904.85;21199 B11904.86;24936 B11904.87;28724 B11904.88;28793 B11904.89;31554 B11904.90;27579 B11904.91;29778 B11904.92;32391 B11904.93;33620 B11904.94;32709 B11904.95;37143 B11904.96;38558 B11904.97;39374 B11904.98;27653 B11904.99;32442 B11904.100;29839 B11904.152;33702 B11904.102;34966 B11904.103;38628 B11904.104;37403 B11904.146;39639 B11904.106;38797 B11904.147;40929 B11904.153;41023 B11904.109;41296 B11904.110;39269 B11904.111;41518 B11904.112;41615 B11904.113;41808 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2536817) 67108864, degreeTerms% "09876 1;09881 -1;19065 -1;20247 -1;21109 -1;21199 -1;27730 -1;28724 -1;31421 -1;31554 -1;27829 -1;29778 -1;33355 -1;33620 -1;33162 -1;37143 -1;39205 -1;39374 -1;32235 -1;32442 -1;33402 -1;33702 -1;38495 -1;38628 -1;39457 -1;39639 -1;39154 -1;40929 -1;41205 -1;41296 -1;40366 -1;41518 -1;41703 -1;41808 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09881 B11904.82;19065 B11904.115;20247 B11904.84;21109 B11904.116;21199 B11904.86;27730 B11904.154;28724 B11904.88;31421 B11904.118;31554 B11904.90;27829 B11904.119;29778 B11904.92;33355 B11904.120;33620 B11904.94;33162 B11904.121;37143 B11904.96;39205 B11904.122;39374 B11904.98;32235 B11904.123;32442 B11904.100;33402 B11904.124;33702 B11904.102;38495 B11904.155;38628 B11904.104;39457 B11904.126;39639 B11904.106;39154 B11904.127;40929 B11904.153;41205 B11904.128;41296 B11904.110;40366 B11904.129;41518 B11904.112;41703 B11904.130;41808 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1428357) 67108864, degreeTerms% "09876 1;09880 -1;19538 -1;20288 -1;21109 -1;21199 -1;28328 -1;28793 -1;31421 -1;31554 -1;32176 -1;32391 -1;33355 -1;33620 -1;38458 -1;38558 -1;39205 -1;39374 -1;29126 -1;29839 -1;33402 -1;33702 -1;37258 -1;37403 -1;39457 -1;39639 -1;40969 -1;41023 -1;41205 -1;41296 -1;41566 -1;41615 -1;41703 -1;41808 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09880 B11904.82;19538 B11904.131;20288 B11904.85;21109 B11904.116;21199 B11904.86;28328 B11904.132;28793 B11904.89;31421 B11904.118;31554 B11904.90;32176 B11904.133;32391 B11904.93;33355 B11904.120;33620 B11904.94;38458 B11904.134;38558 B11904.97;39205 B11904.122;39374 B11904.98;29126 B11904.135;29839 B11904.152;33402 B11904.124;33702 B11904.102;37258 B11904.136;37403 B11904.146;39457 B11904.126;39639 B11904.106;40969 B11904.148;41023 B11904.109;41205 B11904.128;41296 B11904.110;41566 B11904.138;41615 B11904.113;41703 B11904.130;41808 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1208421) 67108864, degreeTerms% "09876 1;09879 -1;22227 -1;24936 -1;27730 -1;28724 -1;28328 -1;28793 -1;31421 -1;31554 -1;23690 -1;32709 -1;33162 -1;37143 -1;38458 -1;38558 -1;39205 -1;39374 -1;28655 -1;34966 -1;38495 -1;38628 -1;37258 -1;37403 -1;39457 -1;39639 -1;33519 -1;39269 -1;40366 -1;41518 -1;41566 -1;41615 -1;41703 -1;41808 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09879 B11904.82;22227 B11904.139;24936 B11904.87;27730 B11904.154;28724 B11904.88;28328 B11904.132;28793 B11904.89;31421 B11904.118;31554 B11904.90;23690 B11904.140;32709 B11904.95;33162 B11904.121;37143 B11904.96;38458 B11904.134;38558 B11904.97;39205 B11904.122;39374 B11904.98;28655 B11904.141;34966 B11904.103;38495 B11904.155;38628 B11904.104;37258 B11904.136;37403 B11904.146;39457 B11904.126;39639 B11904.106;33519 B11904.142;39269 B11904.111;40366 B11904.129;41518 B11904.112;41566 B11904.138;41615 B11904.113;41703 B11904.130;41808 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-889519) 16777216, degreeTerms% "09876 1;09878 -1;22734 -1;27579 -1;27829 -1;29778 -1;32176 -1;32391 -1;33355 -1;33620 -1;23690 -1;32709 -1;33162 -1;37143 -1;38458 -1;38558 -1;39205 -1;39374 -1;31392 -1;38797 -1;39154 -1;40929 -1;40969 -1;41023 -1;41205 -1;41296 -1;33519 -1;39269 -1;40366 -1;41518 -1;41566 -1;41615 -1;41703 -1;41808 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09878 B11904.82;22734 B11904.143;27579 B11904.91;27829 B11904.119;29778 B11904.92;32176 B11904.133;32391 B11904.93;33355 B11904.120;33620 B11904.94;23690 B11904.140;32709 B11904.95;33162 B11904.121;37143 B11904.96;38458 B11904.134;38558 B11904.97;39205 B11904.122;39374 B11904.98;31392 B11904.144;38797 B11904.147;39154 B11904.127;40929 B11904.153;40969 B11904.148;41023 B11904.109;41205 B11904.128;41296 B11904.110;33519 B11904.142;39269 B11904.111;40366 B11904.129;41518 B11904.112;41566 B11904.138;41615 B11904.113;41703 B11904.130;41808 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3229811) 67108864, degreeTerms% "09876 1;09877 -1;26010 -1;27653 -1;32235 -1;32442 -1;29126 -1;29839 -1;33402 -1;33702 -1;28655 -1;34966 -1;38495 -1;38628 -1;37258 -1;37403 -1;39457 -1;39639 -1;31392 -1;38797 -1;39154 -1;40929 -1;40969 -1;41023 -1;41205 -1;41296 -1;33519 -1;39269 -1;40366 -1;41518 -1;41566 -1;41615 -1;41703 -1;41808 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09877 B11904.82;26010 B11904.145;27653 B11904.99;32235 B11904.123;32442 B11904.100;29126 B11904.135;29839 B11904.152;33402 B11904.124;33702 B11904.102;28655 B11904.141;34966 B11904.103;38495 B11904.155;38628 B11904.104;37258 B11904.136;37403 B11904.146;39457 B11904.126;39639 B11904.106;31392 B11904.144;38797 B11904.147;39154 B11904.127;40929 B11904.153;40969 B11904.148;41023 B11904.109;41205 B11904.128;41296 B11904.110;33519 B11904.142;39269 B11904.111;40366 B11904.129;41518 B11904.112;41566 B11904.138;41615 B11904.113;41703 B11904.130;41808 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (59949) 67108864, degreeTerms% "09883 1;09889 -1;18312 -1;20248 -1;20289 -1;21201 -1;24939 -1;28726 -1;28794 -1;31556 -1;27580 -1;29780 -1;32392 -1;33621 -1;32718 -1;37145 -1;38559 -1;39375 -1;27649 -1;32441 -1;29837 -1;33701 -1;34967 -1;38629 -1;37405 -1;39640 -1;38806 -1;40930 -1;41024 -1;41297 -1;39278 -1;41519 -1;41616 -1;41809 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09889 B11904.82;18312 B11904.83;20248 B11904.84;20289 B11904.85;21201 B11904.86;24939 B11904.87;28726 B11904.88;28794 B11904.89;31556 B11904.90;27580 B11904.91;29780 B11904.92;32392 B11904.93;33621 B11904.94;32718 B11904.95;37145 B11904.96;38559 B11904.97;39375 B11904.98;27649 B11904.99;32441 B11904.100;29837 B11904.152;33701 B11904.102;34967 B11904.103;38629 B11904.104;37405 B11904.146;39640 B11904.106;38806 B11904.147;40930 B11904.153;41024 B11904.109;41297 B11904.110;39278 B11904.111;41519 B11904.112;41616 B11904.113;41809 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1746313) 33554432, degreeTerms% "09883 1;09888 -1;19072 -1;20248 -1;21111 -1;21201 -1;27738 -1;28726 -1;31423 -1;31556 -1;27837 -1;29780 -1;33356 -1;33621 -1;33179 -1;37145 -1;39206 -1;39375 -1;32233 -1;32441 -1;33401 -1;33701 -1;38509 -1;38629 -1;39458 -1;39640 -1;39163 -1;40930 -1;41206 -1;41297 -1;40379 -1;41519 -1;41704 -1;41809 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09888 B11904.82;19072 B11904.115;20248 B11904.84;21111 B11904.116;21201 B11904.86;27738 B11904.154;28726 B11904.88;31423 B11904.118;31556 B11904.90;27837 B11904.119;29780 B11904.92;33356 B11904.120;33621 B11904.94;33179 B11904.121;37145 B11904.96;39206 B11904.122;39375 B11904.98;32233 B11904.123;32441 B11904.100;33401 B11904.124;33701 B11904.102;38509 B11904.155;38629 B11904.104;39458 B11904.126;39640 B11904.106;39163 B11904.127;40930 B11904.153;41206 B11904.128;41297 B11904.110;40379 B11904.129;41519 B11904.112;41704 B11904.130;41809 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-842477) 33554432, degreeTerms% "09883 1;09887 -1;19539 -1;20289 -1;21111 -1;21201 -1;28329 -1;28794 -1;31423 -1;31556 -1;32177 -1;32392 -1;33356 -1;33621 -1;38459 -1;38559 -1;39206 -1;39375 -1;29124 -1;29837 -1;33401 -1;33701 -1;37260 -1;37405 -1;39458 -1;39640 -1;40970 -1;41024 -1;41206 -1;41297 -1;41567 -1;41616 -1;41704 -1;41809 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09887 B11904.82;19539 B11904.131;20289 B11904.85;21111 B11904.116;21201 B11904.86;28329 B11904.132;28794 B11904.89;31423 B11904.118;31556 B11904.90;32177 B11904.133;32392 B11904.93;33356 B11904.120;33621 B11904.94;38459 B11904.134;38559 B11904.97;39206 B11904.122;39375 B11904.98;29124 B11904.135;29837 B11904.152;33401 B11904.124;33701 B11904.102;37260 B11904.136;37405 B11904.146;39458 B11904.126;39640 B11904.106;40970 B11904.148;41024 B11904.109;41206 B11904.128;41297 B11904.110;41567 B11904.138;41616 B11904.113;41704 B11904.130;41809 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1056073) 16777216, degreeTerms% "09883 1;09886 -1;22234 -1;24939 -1;27738 -1;28726 -1;28329 -1;28794 -1;31423 -1;31556 -1;23696 -1;32718 -1;33179 -1;37145 -1;38459 -1;38559 -1;39206 -1;39375 -1;28659 -1;34967 -1;38509 -1;38629 -1;37260 -1;37405 -1;39458 -1;39640 -1;33526 -1;39278 -1;40379 -1;41519 -1;41567 -1;41616 -1;41704 -1;41809 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09886 B11904.82;22234 B11904.139;24939 B11904.87;27738 B11904.154;28726 B11904.88;28329 B11904.132;28794 B11904.89;31423 B11904.118;31556 B11904.90;23696 B11904.140;32718 B11904.95;33179 B11904.121;37145 B11904.96;38459 B11904.134;38559 B11904.97;39206 B11904.122;39375 B11904.98;28659 B11904.141;34967 B11904.103;38509 B11904.155;38629 B11904.104;37260 B11904.136;37405 B11904.146;39458 B11904.126;39640 B11904.106;33526 B11904.142;39278 B11904.111;40379 B11904.129;41519 B11904.112;41567 B11904.138;41616 B11904.113;41704 B11904.130;41809 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-634789) 33554432, degreeTerms% "09883 1;09885 -1;22738 -1;27580 -1;27837 -1;29780 -1;32177 -1;32392 -1;33356 -1;33621 -1;23696 -1;32718 -1;33179 -1;37145 -1;38459 -1;38559 -1;39206 -1;39375 -1;31395 -1;38806 -1;39163 -1;40930 -1;40970 -1;41024 -1;41206 -1;41297 -1;33526 -1;39278 -1;40379 -1;41519 -1;41567 -1;41616 -1;41704 -1;41809 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09885 B11904.82;22738 B11904.143;27580 B11904.91;27837 B11904.119;29780 B11904.92;32177 B11904.133;32392 B11904.93;33356 B11904.120;33621 B11904.94;23696 B11904.140;32718 B11904.95;33179 B11904.121;37145 B11904.96;38459 B11904.134;38559 B11904.97;39206 B11904.122;39375 B11904.98;31395 B11904.144;38806 B11904.147;39163 B11904.127;40930 B11904.153;40970 B11904.148;41024 B11904.109;41206 B11904.128;41297 B11904.110;33526 B11904.142;39278 B11904.111;40379 B11904.129;41519 B11904.112;41567 B11904.138;41616 B11904.113;41704 B11904.130;41809 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows12000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12016

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1154183) 67108864, degreeTerms% "09883 1;09884 -1;25993 -1;27649 -1;32233 -1;32441 -1;29124 -1;29837 -1;33401 -1;33701 -1;28659 -1;34967 -1;38509 -1;38629 -1;37260 -1;37405 -1;39458 -1;39640 -1;31395 -1;38806 -1;39163 -1;40930 -1;40970 -1;41024 -1;41206 -1;41297 -1;33526 -1;39278 -1;40379 -1;41519 -1;41567 -1;41616 -1;41704 -1;41809 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09884 B11904.82;25993 B11904.145;27649 B11904.99;32233 B11904.123;32441 B11904.100;29124 B11904.135;29837 B11904.152;33401 B11904.124;33701 B11904.102;28659 B11904.141;34967 B11904.103;38509 B11904.155;38629 B11904.104;37260 B11904.136;37405 B11904.146;39458 B11904.126;39640 B11904.106;31395 B11904.144;38806 B11904.147;39163 B11904.127;40930 B11904.153;40970 B11904.148;41024 B11904.109;41206 B11904.128;41297 B11904.110;33526 B11904.142;39278 B11904.111;40379 B11904.129;41519 B11904.112;41567 B11904.138;41616 B11904.113;41704 B11904.130;41809 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2089585) 67108864, degreeTerms% "09890 1;09896 -1;18313 -1;20249 -1;20286 -1;21202 -1;24937 -1;28727 -1;28790 -1;31557 -1;27581 -1;29783 -1;32394 -1;33624 -1;32711 -1;37147 -1;38563 -1;39379 -1;27651 -1;32439 -1;29834 -1;33698 -1;34965 -1;38625 -1;37399 -1;39634 -1;38798 -1;40931 -1;41021 -1;41298 -1;39270 -1;41520 -1;41613 -1;41810 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09896 B11904.82;18313 B11904.83;20249 B11904.84;20286 B11904.85;21202 B11904.86;24937 B11904.87;28727 B11904.88;28790 B11904.89;31557 B11904.90;27581 B11904.91;29783 B11904.92;32394 B11904.93;33624 B11904.94;32711 B11904.95;37147 B11904.96;38563 B11904.97;39379 B11904.98;27651 B11904.99;32439 B11904.100;29834 B11904.152;33698 B11904.102;34965 B11904.103;38625 B11904.104;37399 B11904.146;39634 B11904.106;38798 B11904.147;40931 B11904.153;41021 B11904.109;41298 B11904.110;39270 B11904.111;41520 B11904.112;41613 B11904.113;41810 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-231131) 33554432, degreeTerms% "09890 1;09895 -1;19086 -1;20249 -1;21112 -1;21202 -1;27745 -1;28727 -1;31424 -1;31557 -1;27864 -1;29783 -1;33359 -1;33624 -1;33174 -1;37147 -1;39210 -1;39379 -1;32231 -1;32439 -1;33398 -1;33698 -1;38507 -1;38625 -1;39452 -1;39634 -1;39162 -1;40931 -1;41207 -1;41298 -1;40375 -1;41520 -1;41705 -1;41810 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09895 B11904.82;19086 B11904.115;20249 B11904.84;21112 B11904.116;21202 B11904.86;27745 B11904.154;28727 B11904.88;31424 B11904.118;31557 B11904.90;27864 B11904.119;29783 B11904.92;33359 B11904.120;33624 B11904.94;33174 B11904.121;37147 B11904.96;39210 B11904.122;39379 B11904.98;32231 B11904.123;32439 B11904.100;33398 B11904.124;33698 B11904.102;38507 B11904.155;38625 B11904.104;39452 B11904.126;39634 B11904.106;39162 B11904.127;40931 B11904.153;41207 B11904.128;41298 B11904.110;40375 B11904.129;41520 B11904.112;41705 B11904.130;41810 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1104947) 33554432, degreeTerms% "09890 1;09894 -1;19509 -1;20286 -1;21112 -1;21202 -1;28325 -1;28790 -1;31424 -1;31557 -1;32180 -1;32394 -1;33359 -1;33624 -1;38461 -1;38563 -1;39210 -1;39379 -1;29087 -1;29834 -1;33398 -1;33698 -1;37254 -1;37399 -1;39452 -1;39634 -1;40967 -1;41021 -1;41207 -1;41298 -1;41564 -1;41613 -1;41705 -1;41810 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09894 B11904.82;19509 B11904.131;20286 B11904.85;21112 B11904.116;21202 B11904.86;28325 B11904.132;28790 B11904.89;31424 B11904.118;31557 B11904.90;32180 B11904.133;32394 B11904.93;33359 B11904.120;33624 B11904.94;38461 B11904.134;38563 B11904.97;39210 B11904.122;39379 B11904.98;29087 B11904.135;29834 B11904.152;33398 B11904.124;33698 B11904.102;37254 B11904.136;37399 B11904.146;39452 B11904.126;39634 B11904.106;40967 B11904.148;41021 B11904.109;41207 B11904.128;41298 B11904.110;41564 B11904.138;41613 B11904.113;41705 B11904.130;41810 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-15537) 16777216, degreeTerms% "09890 1;09893 -1;22228 -1;24937 -1;27745 -1;28727 -1;28325 -1;28790 -1;31424 -1;31557 -1;23691 -1;32711 -1;33174 -1;37147 -1;38461 -1;38563 -1;39210 -1;39379 -1;28656 -1;34965 -1;38507 -1;38625 -1;37254 -1;37399 -1;39452 -1;39634 -1;33521 -1;39270 -1;40375 -1;41520 -1;41564 -1;41613 -1;41705 -1;41810 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09893 B11904.82;22228 B11904.139;24937 B11904.87;27745 B11904.154;28727 B11904.88;28325 B11904.132;28790 B11904.89;31424 B11904.118;31557 B11904.90;23691 B11904.140;32711 B11904.95;33174 B11904.121;37147 B11904.96;38461 B11904.134;38563 B11904.97;39210 B11904.122;39379 B11904.98;28656 B11904.141;34965 B11904.103;38507 B11904.155;38625 B11904.104;37254 B11904.136;37399 B11904.146;39452 B11904.126;39634 B11904.106;33521 B11904.142;39270 B11904.111;40375 B11904.129;41520 B11904.112;41564 B11904.138;41613 B11904.113;41705 B11904.130;41810 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5198525) 67108864, degreeTerms% "09890 1;09892 -1;22735 -1;27581 -1;27864 -1;29783 -1;32180 -1;32394 -1;33359 -1;33624 -1;23691 -1;32711 -1;33174 -1;37147 -1;38461 -1;38563 -1;39210 -1;39379 -1;31393 -1;38798 -1;39162 -1;40931 -1;40967 -1;41021 -1;41207 -1;41298 -1;33521 -1;39270 -1;40375 -1;41520 -1;41564 -1;41613 -1;41705 -1;41810 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09892 B11904.82;22735 B11904.143;27581 B11904.91;27864 B11904.119;29783 B11904.92;32180 B11904.133;32394 B11904.93;33359 B11904.120;33624 B11904.94;23691 B11904.140;32711 B11904.95;33174 B11904.121;37147 B11904.96;38461 B11904.134;38563 B11904.97;39210 B11904.122;39379 B11904.98;31393 B11904.144;38798 B11904.147;39162 B11904.127;40931 B11904.153;40967 B11904.148;41021 B11904.109;41207 B11904.128;41298 B11904.110;33521 B11904.142;39270 B11904.111;40375 B11904.129;41520 B11904.112;41564 B11904.138;41613 B11904.113;41705 B11904.130;41810 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-642987) 33554432, degreeTerms% "09890 1;09891 -1;26009 -1;27651 -1;32231 -1;32439 -1;29087 -1;29834 -1;33398 -1;33698 -1;28656 -1;34965 -1;38507 -1;38625 -1;37254 -1;37399 -1;39452 -1;39634 -1;31393 -1;38798 -1;39162 -1;40931 -1;40967 -1;41021 -1;41207 -1;41298 -1;33521 -1;39270 -1;40375 -1;41520 -1;41564 -1;41613 -1;41705 -1;41810 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09891 B11904.82;26009 B11904.145;27651 B11904.99;32231 B11904.123;32439 B11904.100;29087 B11904.135;29834 B11904.152;33398 B11904.124;33698 B11904.102;28656 B11904.141;34965 B11904.103;38507 B11904.155;38625 B11904.104;37254 B11904.136;37399 B11904.146;39452 B11904.126;39634 B11904.106;31393 B11904.144;38798 B11904.147;39162 B11904.127;40931 B11904.153;40967 B11904.148;41021 B11904.109;41207 B11904.128;41298 B11904.110;33521 B11904.142;39270 B11904.111;40375 B11904.129;41520 B11904.112;41564 B11904.138;41613 B11904.113;41705 B11904.130;41810 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1096065) 33554432, degreeTerms% "09897 1;09903 -1;18314 -1;20250 -1;20287 -1;21204 -1;24940 -1;28728 -1;28792 -1;31559 -1;27577 -1;29781 -1;32393 -1;33623 -1;32714 -1;37149 -1;38564 -1;39380 -1;27652 -1;32440 -1;29836 -1;33699 -1;34968 -1;38626 -1;37401 -1;39635 -1;38801 -1;40932 -1;41022 -1;41299 -1;39273 -1;41521 -1;41614 -1;41811 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09903 B11904.82;18314 B11904.83;20250 B11904.84;20287 B11904.85;21204 B11904.86;24940 B11904.87;28728 B11904.88;28792 B11904.89;31559 B11904.90;27577 B11904.91;29781 B11904.92;32393 B11904.93;33623 B11904.94;32714 B11904.95;37149 B11904.96;38564 B11904.97;39380 B11904.98;27652 B11904.99;32440 B11904.100;29836 B11904.152;33699 B11904.102;34968 B11904.103;38626 B11904.104;37401 B11904.146;39635 B11904.106;38801 B11904.147;40932 B11904.153;41022 B11904.109;41299 B11904.110;39273 B11904.111;41521 B11904.112;41614 B11904.113;41811 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-875723) 16777216, degreeTerms% "09897 1;09902 -1;19087 -1;20250 -1;21114 -1;21204 -1;27747 -1;28728 -1;31426 -1;31559 -1;27855 -1;29781 -1;33358 -1;33623 -1;33177 -1;37149 -1;39211 -1;39380 -1;32232 -1;32440 -1;33399 -1;33699 -1;38508 -1;38626 -1;39453 -1;39635 -1;39146 -1;40932 -1;41208 -1;41299 -1;40378 -1;41521 -1;41706 -1;41811 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09902 B11904.82;19087 B11904.115;20250 B11904.84;21114 B11904.116;21204 B11904.86;27747 B11904.117;28728 B11904.88;31426 B11904.118;31559 B11904.90;27855 B11904.119;29781 B11904.92;33358 B11904.120;33623 B11904.94;33177 B11904.121;37149 B11904.96;39211 B11904.122;39380 B11904.98;32232 B11904.123;32440 B11904.100;33399 B11904.124;33699 B11904.102;38508 B11904.125;38626 B11904.104;39453 B11904.126;39635 B11904.106;39146 B11904.127;40932 B11904.153;41208 B11904.128;41299 B11904.110;40378 B11904.129;41521 B11904.112;41706 B11904.130;41811 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-34731) 2097152, degreeTerms% "09897 1;09901 -1;19517 -1;20287 -1;21114 -1;21204 -1;28327 -1;28792 -1;31426 -1;31559 -1;32178 -1;32393 -1;33358 -1;33623 -1;38462 -1;38564 -1;39211 -1;39380 -1;29104 -1;29836 -1;33399 -1;33699 -1;37256 -1;37401 -1;39453 -1;39635 -1;40968 -1;41022 -1;41208 -1;41299 -1;41565 -1;41614 -1;41706 -1;41811 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09901 B11904.82;19517 B11904.131;20287 B11904.85;21114 B11904.116;21204 B11904.86;28327 B11904.132;28792 B11904.89;31426 B11904.118;31559 B11904.90;32178 B11904.133;32393 B11904.93;33358 B11904.120;33623 B11904.94;38462 B11904.134;38564 B11904.97;39211 B11904.122;39380 B11904.98;29104 B11904.135;29836 B11904.152;33399 B11904.124;33699 B11904.102;37256 B11904.136;37401 B11904.146;39453 B11904.126;39635 B11904.106;40968 B11904.148;41022 B11904.109;41208 B11904.128;41299 B11904.110;41565 B11904.138;41614 B11904.113;41706 B11904.130;41811 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (457337) 33554432, degreeTerms% "09897 1;09900 -1;22231 -1;24940 -1;27747 -1;28728 -1;28327 -1;28792 -1;31426 -1;31559 -1;23693 -1;32714 -1;33177 -1;37149 -1;38462 -1;38564 -1;39211 -1;39380 -1;28662 -1;34968 -1;38508 -1;38626 -1;37256 -1;37401 -1;39453 -1;39635 -1;33524 -1;39273 -1;40378 -1;41521 -1;41565 -1;41614 -1;41706 -1;41811 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09900 B11904.82;22231 B11904.139;24940 B11904.87;27747 B11904.117;28728 B11904.88;28327 B11904.132;28792 B11904.89;31426 B11904.118;31559 B11904.90;23693 B11904.140;32714 B11904.95;33177 B11904.121;37149 B11904.96;38462 B11904.134;38564 B11904.97;39211 B11904.122;39380 B11904.98;28662 B11904.141;34968 B11904.103;38508 B11904.125;38626 B11904.104;37256 B11904.136;37401 B11904.146;39453 B11904.126;39635 B11904.106;33524 B11904.142;39273 B11904.111;40378 B11904.129;41521 B11904.112;41565 B11904.138;41614 B11904.113;41706 B11904.130;41811 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4120201) 67108864, degreeTerms% "09897 1;09899 -1;22720 -1;27577 -1;27855 -1;29781 -1;32178 -1;32393 -1;33358 -1;33623 -1;23693 -1;32714 -1;33177 -1;37149 -1;38462 -1;38564 -1;39211 -1;39380 -1;31387 -1;38801 -1;39146 -1;40932 -1;40968 -1;41022 -1;41208 -1;41299 -1;33524 -1;39273 -1;40378 -1;41521 -1;41565 -1;41614 -1;41706 -1;41811 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09899 B11904.82;22720 B11904.143;27577 B11904.91;27855 B11904.119;29781 B11904.92;32178 B11904.133;32393 B11904.93;33358 B11904.120;33623 B11904.94;23693 B11904.140;32714 B11904.95;33177 B11904.121;37149 B11904.96;38462 B11904.134;38564 B11904.97;39211 B11904.122;39380 B11904.98;31387 B11904.149;38801 B11904.147;39146 B11904.127;40932 B11904.153;40968 B11904.148;41022 B11904.109;41208 B11904.128;41299 B11904.110;33524 B11904.142;39273 B11904.111;40378 B11904.129;41521 B11904.112;41565 B11904.138;41614 B11904.113;41706 B11904.130;41811 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-979567) 67108864, degreeTerms% "09897 1;09898 -1;26011 -1;27652 -1;32232 -1;32440 -1;29104 -1;29836 -1;33399 -1;33699 -1;28662 -1;34968 -1;38508 -1;38626 -1;37256 -1;37401 -1;39453 -1;39635 -1;31387 -1;38801 -1;39146 -1;40932 -1;40968 -1;41022 -1;41208 -1;41299 -1;33524 -1;39273 -1;40378 -1;41521 -1;41565 -1;41614 -1;41706 -1;41811 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09898 B11904.82;26011 B11904.145;27652 B11904.99;32232 B11904.123;32440 B11904.100;29104 B11904.135;29836 B11904.152;33399 B11904.124;33699 B11904.102;28662 B11904.141;34968 B11904.103;38508 B11904.125;38626 B11904.104;37256 B11904.136;37401 B11904.146;39453 B11904.126;39635 B11904.106;31387 B11904.149;38801 B11904.147;39146 B11904.127;40932 B11904.153;40968 B11904.148;41022 B11904.109;41208 B11904.128;41299 B11904.110;33524 B11904.142;39273 B11904.111;40378 B11904.129;41521 B11904.112;41565 B11904.138;41614 B11904.113;41706 B11904.130;41811 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09904 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1109815) 67108864, degreeTerms% "09904 1;09910 -1;18315 -1;20251 -1;20296 -1;21205 -1;24950 -1;28739 -1;28813 -1;31561 -1;27555 -1;29765 -1;32379 -1;33607 -1;32746 -1;37150 -1;38565 -1;39381 -1;27662 -1;32444 -1;29840 -1;33704 -1;34976 -1;38637 -1;37416 -1;39651 -1;38796 -1;40923 -1;41034 -1;41300 -1;39309 -1;41522 -1;41625 -1;41812 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09910 B11904.82;18315 B11904.83;20251 B11904.84;20296 B11904.85;21205 B11904.86;24950 B11904.87;28739 B11904.88;28813 B11904.89;31561 B11904.90;27555 B11904.91;29765 B11904.92;32379 B11904.93;33607 B11904.94;32746 B11904.95;37150 B11904.96;38565 B11904.97;39381 B11904.98;27662 B11904.99;32444 B11904.100;29840 B11904.101;33704 B11904.102;34976 B11904.103;38637 B11904.104;37416 B11904.146;39651 B11904.106;38796 B11904.107;40923 B11904.108;41034 B11904.109;41300 B11904.110;39309 B11904.111;41522 B11904.112;41625 B11904.113;41812 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09904 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-787097) 67108864, degreeTerms% "09904 1;09909 -1;19088 -1;20251 -1;21115 -1;21205 -1;27748 -1;28739 -1;31428 -1;31561 -1;27847 -1;29765 -1;33343 -1;33607 -1;33199 -1;37150 -1;39212 -1;39381 -1;32237 -1;32444 -1;33404 -1;33704 -1;38519 -1;38637 -1;39469 -1;39651 -1;39123 -1;40923 -1;41209 -1;41300 -1;40390 -1;41522 -1;41707 -1;41812 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09909 B11904.82;19088 B11904.115;20251 B11904.84;21115 B11904.116;21205 B11904.86;27748 B11904.117;28739 B11904.88;31428 B11904.118;31561 B11904.90;27847 B11904.119;29765 B11904.92;33343 B11904.120;33607 B11904.94;33199 B11904.121;37150 B11904.96;39212 B11904.122;39381 B11904.98;32237 B11904.123;32444 B11904.100;33404 B11904.124;33704 B11904.102;38519 B11904.125;38637 B11904.104;39469 B11904.126;39651 B11904.106;39123 B11904.127;40923 B11904.108;41209 B11904.128;41300 B11904.110;40390 B11904.129;41522 B11904.112;41707 B11904.130;41812 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09904 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-498277) 33554432, degreeTerms% "09904 1;09908 -1;19544 -1;20296 -1;21115 -1;21205 -1;28339 -1;28813 -1;31428 -1;31561 -1;32165 -1;32379 -1;33343 -1;33607 -1;38463 -1;38565 -1;39212 -1;39381 -1;29127 -1;29840 -1;33404 -1;33704 -1;37280 -1;37416 -1;39469 -1;39651 -1;40971 -1;41034 -1;41209 -1;41300 -1;41576 -1;41625 -1;41707 -1;41812 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09908 B11904.82;19544 B11904.131;20296 B11904.85;21115 B11904.116;21205 B11904.86;28339 B11904.132;28813 B11904.89;31428 B11904.118;31561 B11904.90;32165 B11904.133;32379 B11904.93;33343 B11904.120;33607 B11904.94;38463 B11904.134;38565 B11904.97;39212 B11904.122;39381 B11904.98;29127 B11904.135;29840 B11904.101;33404 B11904.124;33704 B11904.102;37280 B11904.136;37416 B11904.146;39469 B11904.126;39651 B11904.106;40971 B11904.137;41034 B11904.109;41209 B11904.128;41300 B11904.110;41576 B11904.138;41625 B11904.113;41707 B11904.130;41812 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows12016
end
end
