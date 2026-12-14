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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01884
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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885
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
