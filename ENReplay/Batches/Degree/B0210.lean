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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13440
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import ENReplay.Keys.P021
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P045
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P064
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P048

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows13440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11455 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-558143) 33554432, degreeTerms% "11455 1;11459 -1;19778 -1;20752 -1;21327 -1;21473 -1;29311 -2;30226 -2;34150 -2;34582 -2;37594 -1;37807 -1;40682 -1;40821 -1;35301 -1;35566 -1;36301 -1;36569 -1;41617 -2;41818 -2;42535 -2;42764 -2;43005 -1;43062 -1;43310 -1;43363 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11459 B13440.0;19778 B13440.1;20752 B13440.2;21327 B13440.3;21473 B13440.4;29311 B13440.5;30226 B13440.6;34150 B13440.7;34582 B13440.8;29311 B13440.9;30226 B13440.10;34150 B13440.11;34582 B13440.12;37594 B13440.13;37807 B13440.14;40682 B13440.15;40821 B13440.16;35301 B13440.17;35566 B13440.18;36301 B13440.19;36569 B13440.20;41617 B13440.21;41818 B13440.22;42535 B13440.23;42764 B13440.24;41617 B13440.25;41818 B13440.26;42535 B13440.27;42764 B13440.28;43005 B13440.29;43062 B13440.30;43310 B13440.31;43363 B13440.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11455 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-321439) 16777216, degreeTerms% "11455 1;11458 -1;20994 -1;21256 -1;21327 -1;21473 -1;33290 -2;33816 -2;34150 -2;34582 -2;40453 -1;40541 -1;40682 -1;40821 -1;35953 -1;36240 -1;36301 -1;36569 -1;42195 -2;42318 -2;42535 -2;42764 -2;43189 -1;43265 -1;43310 -1;43363 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11458 B13440.0;20994 B13440.33;21256 B13440.34;21327 B13440.3;21473 B13440.4;33290 B13440.35;33816 B13440.36;34150 B13440.7;34582 B13440.8;33290 B13440.37;33816 B13440.38;34150 B13440.11;34582 B13440.12;40453 B13440.39;40541 B13440.40;40682 B13440.15;40821 B13440.16;35953 B13440.41;36240 B13440.42;36301 B13440.19;36569 B13440.20;42195 B13440.43;42318 B13440.44;42535 B13440.23;42764 B13440.24;42195 B13440.45;42318 B13440.46;42535 B13440.27;42764 B13440.28;43189 B13440.47;43265 B13440.48;43310 B13440.31;43363 B13440.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11455 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1086069) 67108864, degreeTerms% "11455 1;11457 -1;26715 -1;28070 -1;29311 -1;30226 -1;33290 -1;33816 -1;34150 -1;34582 -1;33876 -1;35862 -1;37594 -1;37807 -1;40453 -1;40541 -1;40682 -1;40821 -1;39317 -1;41483 -1;41617 -1;41818 -1;42195 -1;42318 -1;42535 -1;42764 -1;42386 -1;42892 -1;43005 -1;43062 -1;43189 -1;43265 -1;43310 -1;43363 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11457 B13440.49;26715 B13440.50;28070 B13440.51;29311 B13440.5;30226 B13440.6;33290 B13440.35;33816 B13440.36;34150 B13440.7;34582 B13440.8;33876 B13440.52;35862 B13440.53;37594 B13440.13;37807 B13440.14;40453 B13440.39;40541 B13440.40;40682 B13440.15;40821 B13440.16;39317 B13440.54;41483 B13440.55;41617 B13440.21;41818 B13440.22;42195 B13440.43;42318 B13440.44;42535 B13440.23;42764 B13440.24;42386 B13440.56;42892 B13440.57;43005 B13440.29;43062 B13440.30;43189 B13440.47;43265 B13440.48;43310 B13440.31;43363 B13440.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1086069) 67108864, degreeTerms% "11455 1;11457 -1;26715 -1;28070 -1;29311 -1;30226 -1;33290 -1;33816 -1;34150 -1;34582 -1;33876 -1;35862 -1;37594 -1;37807 -1;40453 -1;40541 -1;40682 -1;40821 -1;39317 -1;41483 -1;41617 -1;41818 -1;42195 -1;42318 -1;42535 -1;42764 -1;42386 -1;42892 -1;43005 -1;43062 -1;43189 -1;43265 -1;43310 -1;43363 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11455 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-148093) 8388608, degreeTerms% "11455 1;11456 -1;34892 -1;35125 -1;35301 -1;35566 -1;35953 -1;36240 -1;36301 -1;36569 -1;39317 -2;41483 -2;41617 -2;41818 -2;42195 -2;42318 -2;42535 -2;42764 -2;42386 -1;42892 -1;43005 -1;43062 -1;43189 -1;43265 -1;43310 -1;43363 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11456 B13440.0;34892 B13440.58;35125 B13440.59;35301 B13440.17;35566 B13440.18;35953 B13440.41;36240 B13440.42;36301 B13440.19;36569 B13440.20;39317 B13440.54;41483 B13440.55;41617 B13440.21;41818 B13440.22;42195 B13440.43;42318 B13440.44;42535 B13440.23;42764 B13440.24;39317 B13440.60;41483 B13440.61;41617 B13440.25;41818 B13440.26;42195 B13440.45;42318 B13440.46;42535 B13440.27;42764 B13440.28;42386 B13440.56;42892 B13440.57;43005 B13440.29;43062 B13440.30;43189 B13440.47;43265 B13440.48;43310 B13440.31;43363 B13440.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11461 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-856937) 16777216, degreeTerms% "11461 1;11467 -1;19332 -1;20754 -1;21255 -1;21474 -1;28068 -1;30227 -1;33817 -1;34583 -1;28072 -1;30229 -1;33819 -1;34584 -1;35861 -1;37809 -1;40543 -1;40824 -1;35127 -1;35569 -1;36243 -1;36572 -1;41485 -1;41821 -1;42321 -1;42768 -1;41486 -1;41822 -1;42322 -1;42769 -1;42894 -1;43064 -1;43266 -1;43364 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11467 B13440.0;19332 B13440.62;20754 B13440.2;21255 B13440.63;21474 B13440.4;28068 B13440.64;30227 B13440.6;33817 B13440.36;34583 B13440.8;28072 B13440.65;30229 B13440.10;33819 B13440.38;34584 B13440.12;35861 B13440.53;37809 B13440.14;40543 B13440.40;40824 B13440.16;35127 B13440.59;35569 B13440.18;36243 B13440.42;36572 B13440.20;41485 B13440.55;41821 B13440.22;42321 B13440.44;42768 B13440.24;41486 B13440.61;41822 B13440.26;42322 B13440.46;42769 B13440.28;42894 B13440.66;43064 B13440.30;43266 B13440.48;43364 B13440.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11461 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3354565) 33554432, degreeTerms% "11461 1;11466 -1;19783 -1;20754 -1;21331 -1;21474 -1;29316 -1;30227 -1;34155 -1;34583 -1;29318 -1;30229 -1;34157 -1;34584 -1;37596 -1;37809 -1;40685 -1;40824 -1;35307 -1;35569 -1;36307 -1;36572 -1;41621 -1;41821 -1;42540 -1;42768 -1;41622 -1;41822 -1;42541 -1;42769 -1;43008 -1;43064 -1;43311 -1;43364 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11466 B13440.0;19783 B13440.1;20754 B13440.2;21331 B13440.3;21474 B13440.4;29316 B13440.5;30227 B13440.6;34155 B13440.7;34583 B13440.8;29318 B13440.9;30229 B13440.10;34157 B13440.11;34584 B13440.12;37596 B13440.13;37809 B13440.14;40685 B13440.15;40824 B13440.16;35307 B13440.17;35569 B13440.18;36307 B13440.19;36572 B13440.20;41621 B13440.21;41821 B13440.22;42540 B13440.23;42768 B13440.24;41622 B13440.25;41822 B13440.26;42541 B13440.27;42769 B13440.28;43008 B13440.29;43064 B13440.30;43311 B13440.31;43364 B13440.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11461 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3355511) 33554432, degreeTerms% "11461 1;11465 -1;20970 -1;21255 -1;21331 -1;21474 -1;33291 -1;33817 -1;34155 -1;34583 -1;33293 -1;33819 -1;34157 -1;34584 -1;40455 -1;40543 -1;40685 -1;40824 -1;35932 -1;36243 -1;36307 -1;36572 -1;42198 -1;42321 -1;42540 -1;42768 -1;42199 -1;42322 -1;42541 -1;42769 -1;43190 -1;43266 -1;43311 -1;43364 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11465 B13440.0;20970 B13440.33;21255 B13440.63;21331 B13440.3;21474 B13440.4;33291 B13440.35;33817 B13440.36;34155 B13440.7;34583 B13440.8;33293 B13440.37;33819 B13440.38;34157 B13440.11;34584 B13440.12;40455 B13440.39;40543 B13440.40;40685 B13440.15;40824 B13440.16;35932 B13440.41;36243 B13440.42;36307 B13440.19;36572 B13440.20;42198 B13440.43;42321 B13440.44;42540 B13440.23;42768 B13440.24;42199 B13440.45;42322 B13440.46;42541 B13440.27;42769 B13440.28;43190 B13440.47;43266 B13440.48;43311 B13440.31;43364 B13440.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11461 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2098403) 67108864, degreeTerms% "11461 1;11464 -1;26680 -1;28068 -1;29316 -1;30227 -1;33291 -1;33817 -1;34155 -1;34583 -1;33860 -1;35861 -1;37596 -1;37809 -1;40455 -1;40543 -1;40685 -1;40824 -1;39293 -1;41485 -1;41621 -1;41821 -1;42198 -1;42321 -1;42540 -1;42768 -1;42372 -1;42894 -1;43008 -1;43064 -1;43190 -1;43266 -1;43311 -1;43364 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11464 B13440.0;26680 B13440.50;28068 B13440.64;29316 B13440.5;30227 B13440.6;33291 B13440.35;33817 B13440.36;34155 B13440.7;34583 B13440.8;33860 B13440.52;35861 B13440.53;37596 B13440.13;37809 B13440.14;40455 B13440.39;40543 B13440.40;40685 B13440.15;40824 B13440.16;39293 B13440.54;41485 B13440.55;41621 B13440.21;41821 B13440.22;42198 B13440.43;42321 B13440.44;42540 B13440.23;42768 B13440.24;42372 B13440.56;42894 B13440.66;43008 B13440.29;43064 B13440.30;43190 B13440.47;43266 B13440.48;43311 B13440.31;43364 B13440.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11461 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2680123) 67108864, degreeTerms% "11461 1;11463 -1;26716 -1;28072 -1;29318 -1;30229 -1;33293 -1;33819 -1;34157 -1;34584 -1;33860 -1;35861 -1;37596 -1;37809 -1;40455 -1;40543 -1;40685 -1;40824 -1;39323 -1;41486 -1;41622 -1;41822 -1;42199 -1;42322 -1;42541 -1;42769 -1;42372 -1;42894 -1;43008 -1;43064 -1;43190 -1;43266 -1;43311 -1;43364 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11463 B13440.0;26716 B13440.67;28072 B13440.65;29318 B13440.9;30229 B13440.10;33293 B13440.37;33819 B13440.38;34157 B13440.11;34584 B13440.12;33860 B13440.52;35861 B13440.53;37596 B13440.13;37809 B13440.14;40455 B13440.39;40543 B13440.40;40685 B13440.15;40824 B13440.16;39323 B13440.60;41486 B13440.61;41622 B13440.25;41822 B13440.26;42199 B13440.45;42322 B13440.46;42541 B13440.27;42769 B13440.28;42372 B13440.56;42894 B13440.66;43008 B13440.29;43064 B13440.30;43190 B13440.47;43266 B13440.48;43311 B13440.31;43364 B13440.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11461 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2302865) 67108864, degreeTerms% "11461 1;11462 -1;34894 -1;35127 -1;35307 -1;35569 -1;35932 -1;36243 -1;36307 -1;36572 -1;39293 -1;41485 -1;41621 -1;41821 -1;42198 -1;42321 -1;42540 -1;42768 -1;39323 -1;41486 -1;41622 -1;41822 -1;42199 -1;42322 -1;42541 -1;42769 -1;42372 -1;42894 -1;43008 -1;43064 -1;43190 -1;43266 -1;43311 -1;43364 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11462 B13440.0;34894 B13440.58;35127 B13440.59;35307 B13440.17;35569 B13440.18;35932 B13440.41;36243 B13440.42;36307 B13440.19;36572 B13440.20;39293 B13440.54;41485 B13440.55;41621 B13440.21;41821 B13440.22;42198 B13440.43;42321 B13440.44;42540 B13440.23;42768 B13440.24;39323 B13440.60;41486 B13440.61;41622 B13440.25;41822 B13440.26;42199 B13440.45;42322 B13440.46;42541 B13440.27;42769 B13440.28;42372 B13440.56;42894 B13440.66;43008 B13440.29;43064 B13440.30;43190 B13440.47;43266 B13440.48;43311 B13440.31;43364 B13440.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11468 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-955221) 67108864, degreeTerms% "11468 1;11474 -1;19333 -1;20755 -1;21250 -1;21475 -1;28065 -1;30230 -1;33821 -1;34586 -1;28073 -1;30235 -1;33828 -1;34590 -1;35857 -1;37814 -1;40546 -1;40832 -1;35134 -1;35576 -1;36245 -1;36583 -1;41483 -1;41830 -1;42328 -1;42782 -1;41489 -1;41832 -1;42332 -1;42784 -1;42892 -1;43065 -1;43267 -1;43365 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11474 B13440.0;19333 B13440.62;20755 B13440.2;21250 B13440.63;21475 B13440.4;28065 B13440.64;30230 B13440.6;33821 B13440.36;34586 B13440.8;28073 B13440.65;30235 B13440.10;33828 B13440.38;34590 B13440.12;35857 B13440.53;37814 B13440.14;40546 B13440.40;40832 B13440.16;35134 B13440.59;35576 B13440.18;36245 B13440.68;36583 B13440.20;41483 B13440.69;41830 B13440.22;42328 B13440.44;42782 B13440.24;41489 B13440.61;41832 B13440.26;42332 B13440.46;42784 B13440.28;42892 B13440.66;43065 B13440.30;43267 B13440.48;43365 B13440.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11468 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1130593) 67108864, degreeTerms% "11468 1;11473 -1;19800 -1;20755 -1;21347 -1;21475 -1;29341 -1;30230 -1;34185 -1;34586 -1;29346 -1;30235 -1;34192 -1;34590 -1;37598 -1;37814 -1;40689 -1;40832 -1;35339 -1;35576 -1;36339 -1;36583 -1;41631 -1;41830 -1;42554 -1;42782 -1;41635 -1;41832 -1;42558 -1;42784 -1;43016 -1;43065 -1;43312 -1;43365 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11473 B13440.0;19800 B13440.1;20755 B13440.2;21347 B13440.3;21475 B13440.4;29341 B13440.5;30230 B13440.6;34185 B13440.7;34586 B13440.8;29346 B13440.9;30235 B13440.10;34192 B13440.11;34590 B13440.12;37598 B13440.13;37814 B13440.14;40689 B13440.15;40832 B13440.16;35339 B13440.17;35576 B13440.18;36339 B13440.19;36583 B13440.20;41631 B13440.21;41830 B13440.22;42554 B13440.23;42782 B13440.24;41635 B13440.25;41832 B13440.26;42558 B13440.27;42784 B13440.28;43016 B13440.29;43065 B13440.30;43312 B13440.31;43365 B13440.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11468 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-950931) 67108864, degreeTerms% "11468 1;11472 -1;20961 -1;21250 -1;21347 -1;21475 -1;33295 -1;33821 -1;34185 -1;34586 -1;33302 -1;33828 -1;34192 -1;34590 -1;40460 -1;40546 -1;40689 -1;40832 -1;35926 -1;36245 -1;36339 -1;36583 -1;42213 -1;42328 -1;42554 -1;42782 -1;42217 -1;42332 -1;42558 -1;42784 -1;43191 -1;43267 -1;43312 -1;43365 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11472 B13440.0;20961 B13440.33;21250 B13440.63;21347 B13440.3;21475 B13440.4;33295 B13440.35;33821 B13440.36;34185 B13440.7;34586 B13440.8;33302 B13440.37;33828 B13440.38;34192 B13440.11;34590 B13440.12;40460 B13440.39;40546 B13440.40;40689 B13440.15;40832 B13440.16;35926 B13440.41;36245 B13440.68;36339 B13440.19;36583 B13440.20;42213 B13440.43;42328 B13440.44;42554 B13440.23;42782 B13440.24;42217 B13440.45;42332 B13440.46;42558 B13440.27;42784 B13440.28;43191 B13440.47;43267 B13440.48;43312 B13440.31;43365 B13440.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11468 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-593503) 33554432, degreeTerms% "11468 1;11471 -1;26673 -1;28065 -1;29341 -1;30230 -1;33295 -1;33821 -1;34185 -1;34586 -1;33853 -1;35857 -1;37598 -1;37814 -1;40460 -1;40546 -1;40689 -1;40832 -1;39290 -1;41483 -1;41631 -1;41830 -1;42213 -1;42328 -1;42554 -1;42782 -1;42367 -1;42892 -1;43016 -1;43065 -1;43191 -1;43267 -1;43312 -1;43365 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11471 B13440.0;26673 B13440.50;28065 B13440.64;29341 B13440.5;30230 B13440.6;33295 B13440.35;33821 B13440.36;34185 B13440.7;34586 B13440.8;33853 B13440.52;35857 B13440.53;37598 B13440.13;37814 B13440.14;40460 B13440.39;40546 B13440.40;40689 B13440.15;40832 B13440.16;39290 B13440.54;41483 B13440.69;41631 B13440.21;41830 B13440.22;42213 B13440.43;42328 B13440.44;42554 B13440.23;42782 B13440.24;42367 B13440.56;42892 B13440.66;43016 B13440.29;43065 B13440.30;43191 B13440.47;43267 B13440.48;43312 B13440.31;43365 B13440.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11468 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-884289) 67108864, degreeTerms% "11468 1;11470 -1;26717 -1;28073 -1;29346 -1;30235 -1;33302 -1;33828 -1;34192 -1;34590 -1;33853 -1;35857 -1;37598 -1;37814 -1;40460 -1;40546 -1;40689 -1;40832 -1;39344 -1;41489 -1;41635 -1;41832 -1;42217 -1;42332 -1;42558 -1;42784 -1;42367 -1;42892 -1;43016 -1;43065 -1;43191 -1;43267 -1;43312 -1;43365 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11470 B13440.0;26717 B13440.67;28073 B13440.65;29346 B13440.9;30235 B13440.10;33302 B13440.37;33828 B13440.38;34192 B13440.11;34590 B13440.12;33853 B13440.52;35857 B13440.53;37598 B13440.13;37814 B13440.14;40460 B13440.39;40546 B13440.40;40689 B13440.15;40832 B13440.16;39344 B13440.60;41489 B13440.61;41635 B13440.25;41832 B13440.26;42217 B13440.45;42332 B13440.46;42558 B13440.27;42784 B13440.28;42367 B13440.56;42892 B13440.66;43016 B13440.29;43065 B13440.30;43191 B13440.47;43267 B13440.48;43312 B13440.31;43365 B13440.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13456

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11468 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-640073) 33554432, degreeTerms% "11468 1;11469 -1;34901 -1;35134 -1;35339 -1;35576 -1;35926 -1;36245 -1;36339 -1;36583 -1;39290 -1;41483 -1;41631 -1;41830 -1;42213 -1;42328 -1;42554 -1;42782 -1;39344 -1;41489 -1;41635 -1;41832 -1;42217 -1;42332 -1;42558 -1;42784 -1;42367 -1;42892 -1;43016 -1;43065 -1;43191 -1;43267 -1;43312 -1;43365 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11469 B13440.0;34901 B13440.58;35134 B13440.59;35339 B13440.17;35576 B13440.18;35926 B13440.41;36245 B13440.68;36339 B13440.19;36583 B13440.20;39290 B13440.54;41483 B13440.69;41631 B13440.21;41830 B13440.22;42213 B13440.43;42328 B13440.44;42554 B13440.23;42782 B13440.24;39344 B13440.60;41489 B13440.61;41635 B13440.25;41832 B13440.26;42217 B13440.45;42332 B13440.46;42558 B13440.27;42784 B13440.28;42367 B13440.56;42892 B13440.66;43016 B13440.29;43065 B13440.30;43191 B13440.47;43267 B13440.48;43312 B13440.31;43365 B13440.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11475 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-195193) 8388608, degreeTerms% "11475 1;11480 -1;19334 -1;20756 -1;21251 -1;21476 -1;28069 -2;30232 -2;33823 -2;34588 -2;35859 -1;37815 -1;40547 -1;40833 -1;35135 -1;35577 -1;36246 -1;36584 -1;41488 -2;41831 -2;42329 -2;42783 -2;42893 -1;43066 -1;43268 -1;43366 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11480 B13440.0;19334 B13440.62;20756 B13440.2;21251 B13440.63;21476 B13440.4;28069 B13440.64;30232 B13440.6;33823 B13440.36;34588 B13440.8;28069 B13440.70;30232 B13440.10;33823 B13440.38;34588 B13440.12;35859 B13440.53;37815 B13440.14;40547 B13440.40;40833 B13440.16;35135 B13440.59;35577 B13440.18;36246 B13440.68;36584 B13440.20;41488 B13440.69;41831 B13440.22;42329 B13440.44;42783 B13440.24;41488 B13440.71;41831 B13440.26;42329 B13440.46;42783 B13440.28;42893 B13440.66;43066 B13440.30;43268 B13440.48;43366 B13440.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11475 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-620431) 33554432, degreeTerms% "11475 1;11479 -1;19801 -1;20756 -1;21348 -1;21476 -1;29343 -2;30232 -2;34187 -2;34588 -2;37600 -1;37815 -1;40690 -1;40833 -1;35340 -1;35577 -1;36340 -1;36584 -1;41632 -2;41831 -2;42555 -2;42783 -2;43017 -1;43066 -1;43313 -1;43366 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11479 B13440.0;19801 B13440.1;20756 B13440.2;21348 B13440.3;21476 B13440.4;29343 B13440.5;30232 B13440.6;34187 B13440.7;34588 B13440.8;29343 B13440.9;30232 B13440.10;34187 B13440.11;34588 B13440.12;37600 B13440.13;37815 B13440.14;40690 B13440.15;40833 B13440.16;35340 B13440.17;35577 B13440.18;36340 B13440.19;36584 B13440.20;41632 B13440.21;41831 B13440.22;42555 B13440.23;42783 B13440.24;41632 B13440.25;41831 B13440.26;42555 B13440.27;42783 B13440.28;43017 B13440.29;43066 B13440.30;43313 B13440.31;43366 B13440.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11475 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-522451) 16777216, degreeTerms% "11475 1;11478 -1;20962 -1;21251 -1;21348 -1;21476 -1;33297 -2;33823 -2;34187 -2;34588 -2;40461 -1;40547 -1;40690 -1;40833 -1;35927 -1;36246 -1;36340 -1;36584 -1;42214 -2;42329 -2;42555 -2;42783 -2;43192 -1;43268 -1;43313 -1;43366 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11478 B13440.0;20962 B13440.33;21251 B13440.63;21348 B13440.3;21476 B13440.4;33297 B13440.35;33823 B13440.36;34187 B13440.7;34588 B13440.8;33297 B13440.37;33823 B13440.38;34187 B13440.11;34588 B13440.12;40461 B13440.39;40547 B13440.40;40690 B13440.15;40833 B13440.16;35927 B13440.41;36246 B13440.68;36340 B13440.19;36584 B13440.20;42214 B13440.43;42329 B13440.44;42555 B13440.23;42783 B13440.24;42214 B13440.45;42329 B13440.46;42555 B13440.27;42783 B13440.28;43192 B13440.47;43268 B13440.48;43313 B13440.31;43366 B13440.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11475 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1000205) 67108864, degreeTerms% "11475 1;11477 -1;26681 -1;28069 -1;29343 -1;30232 -1;33297 -1;33823 -1;34187 -1;34588 -1;33855 -1;35859 -1;37600 -1;37815 -1;40461 -1;40547 -1;40690 -1;40833 -1;39299 -1;41488 -1;41632 -1;41831 -1;42214 -1;42329 -1;42555 -1;42783 -1;42368 -1;42893 -1;43017 -1;43066 -1;43192 -1;43268 -1;43313 -1;43366 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11477 B13440.49;26681 B13440.50;28069 B13440.64;29343 B13440.5;30232 B13440.6;33297 B13440.35;33823 B13440.36;34187 B13440.7;34588 B13440.8;33855 B13440.52;35859 B13440.53;37600 B13440.13;37815 B13440.14;40461 B13440.39;40547 B13440.40;40690 B13440.15;40833 B13440.16;39299 B13440.54;41488 B13440.69;41632 B13440.21;41831 B13440.22;42214 B13440.43;42329 B13440.44;42555 B13440.23;42783 B13440.24;42368 B13440.56;42893 B13440.66;43017 B13440.29;43066 B13440.30;43192 B13440.47;43268 B13440.48;43313 B13440.31;43366 B13440.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1000205) 67108864, degreeTerms% "11475 1;11477 -1;26681 -1;28069 -1;29343 -1;30232 -1;33297 -1;33823 -1;34187 -1;34588 -1;33855 -1;35859 -1;37600 -1;37815 -1;40461 -1;40547 -1;40690 -1;40833 -1;39299 -1;41488 -1;41632 -1;41831 -1;42214 -1;42329 -1;42555 -1;42783 -1;42368 -1;42893 -1;43017 -1;43066 -1;43192 -1;43268 -1;43313 -1;43366 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11475 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-627429) 33554432, degreeTerms% "11475 1;11476 -1;34902 -1;35135 -1;35340 -1;35577 -1;35927 -1;36246 -1;36340 -1;36584 -1;39299 -2;41488 -2;41632 -2;41831 -2;42214 -2;42329 -2;42555 -2;42783 -2;42368 -1;42893 -1;43017 -1;43066 -1;43192 -1;43268 -1;43313 -1;43366 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11476 B13440.0;34902 B13440.58;35135 B13440.59;35340 B13440.17;35577 B13440.18;35927 B13440.41;36246 B13440.68;36340 B13440.19;36584 B13440.20;39299 B13440.54;41488 B13440.69;41632 B13440.21;41831 B13440.22;42214 B13440.43;42329 B13440.44;42555 B13440.23;42783 B13440.24;39299 B13440.60;41488 B13440.71;41632 B13440.25;41831 B13440.26;42214 B13440.45;42329 B13440.46;42555 B13440.27;42783 B13440.28;42368 B13440.56;42893 B13440.66;43017 B13440.29;43066 B13440.30;43192 B13440.47;43268 B13440.48;43313 B13440.31;43366 B13440.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11481 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-720549) 33554432, degreeTerms% "11481 1;11486 -1;19802 -1;20757 -1;21300 -1;21477 -1;29503 -2;30236 -2;34195 -2;34593 -2;37709 -1;37816 -1;40693 -1;40834 -1;35343 -1;35580 -1;36282 -1;36587 -1;41637 -2;41833 -2;42560 -2;42785 -2;43138 -1;43280 -1;43395 -1;43469 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11486 B13440.72;19802 B13440.73;20757 B13440.74;21300 B13440.75;21477 B13440.76;29503 B13440.77;30236 B13440.78;34195 B13440.79;34593 B13440.80;29503 B13440.81;30236 B13440.82;34195 B13440.83;34593 B13440.84;37709 B13440.85;37816 B13440.86;40693 B13440.87;40834 B13440.88;35343 B13440.89;35580 B13440.90;36282 B13440.91;36587 B13440.92;41637 B13440.93;41833 B13440.94;42560 B13440.95;42785 B13440.96;41637 B13440.97;41833 B13440.98;42560 B13440.99;42785 B13440.100;43138 B13440.101;43280 B13440.102;43395 B13440.103;43469 B13440.104"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11481 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1427577) 67108864, degreeTerms% "11481 1;11485 -1;19831 -1;20757 -1;21333 -1;21477 -1;29548 -2;30236 -2;34250 -2;34593 -2;37738 -1;37816 -1;40731 -1;40834 -1;35376 -1;35580 -1;36319 -1;36587 -1;41692 -2;41833 -2;42620 -2;42785 -2;43166 -1;43280 -1;43423 -1;43469 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11485 B13440.72;19831 B13440.105;20757 B13440.74;21333 B13440.106;21477 B13440.76;29548 B13440.107;30236 B13440.78;34250 B13440.108;34593 B13440.80;29548 B13440.109;30236 B13440.82;34250 B13440.110;34593 B13440.84;37738 B13440.111;37816 B13440.86;40731 B13440.112;40834 B13440.88;35376 B13440.113;35580 B13440.90;36319 B13440.114;36587 B13440.92;41692 B13440.115;41833 B13440.94;42620 B13440.116;42785 B13440.96;41692 B13440.117;41833 B13440.98;42620 B13440.118;42785 B13440.100;43166 B13440.119;43280 B13440.102;43423 B13440.120;43469 B13440.104"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11481 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-530725) 33554432, degreeTerms% "11481 1;11484 -1;20857 -1;21300 -1;21333 -1;21477 -1;33831 -2;34195 -2;34250 -2;34593 -2;40550 -1;40693 -1;40731 -1;40834 -1;35726 -1;36282 -1;36319 -1;36587 -1;42334 -2;42560 -2;42620 -2;42785 -2;43367 -1;43395 -1;43423 -1;43469 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11484 B13440.72;20857 B13440.121;21300 B13440.75;21333 B13440.106;21477 B13440.76;33831 B13440.122;34195 B13440.79;34250 B13440.108;34593 B13440.80;33831 B13440.123;34195 B13440.83;34250 B13440.110;34593 B13440.84;40550 B13440.124;40693 B13440.87;40731 B13440.112;40834 B13440.88;35726 B13440.125;36282 B13440.91;36319 B13440.114;36587 B13440.92;42334 B13440.126;42560 B13440.95;42620 B13440.116;42785 B13440.96;42334 B13440.127;42560 B13440.99;42620 B13440.118;42785 B13440.100;43367 B13440.128;43395 B13440.103;43423 B13440.120;43469 B13440.104"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11481 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (459997) 67108864, degreeTerms% "11481 1;11483 -1;28930 -1;29503 -1;29548 -1;30236 -1;33831 -1;34195 -1;34250 -1;34593 -1;37502 -1;37709 -1;37738 -1;37816 -1;40550 -1;40693 -1;40731 -1;40834 -1;40405 -1;41637 -1;41692 -1;41833 -1;42334 -1;42560 -1;42620 -1;42785 -1;43067 -1;43138 -1;43166 -1;43280 -1;43367 -1;43395 -1;43423 -1;43469 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11483 B13440.129;28930 B13440.130;29503 B13440.77;29548 B13440.107;30236 B13440.78;33831 B13440.122;34195 B13440.79;34250 B13440.108;34593 B13440.80;37502 B13440.131;37709 B13440.85;37738 B13440.111;37816 B13440.86;40550 B13440.124;40693 B13440.87;40731 B13440.112;40834 B13440.88;40405 B13440.132;41637 B13440.93;41692 B13440.115;41833 B13440.94;42334 B13440.126;42560 B13440.95;42620 B13440.116;42785 B13440.96;43067 B13440.133;43138 B13440.101;43166 B13440.119;43280 B13440.102;43367 B13440.128;43395 B13440.103;43423 B13440.120;43469 B13440.104"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (459997) 67108864, degreeTerms% "11481 1;11483 -1;28930 -1;29503 -1;29548 -1;30236 -1;33831 -1;34195 -1;34250 -1;34593 -1;37502 -1;37709 -1;37738 -1;37816 -1;40550 -1;40693 -1;40731 -1;40834 -1;40405 -1;41637 -1;41692 -1;41833 -1;42334 -1;42560 -1;42620 -1;42785 -1;43067 -1;43138 -1;43166 -1;43280 -1;43367 -1;43395 -1;43423 -1;43469 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11481 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-916347) 67108864, degreeTerms% "11481 1;11482 -1;35138 -1;35343 -1;35376 -1;35580 -1;35726 -1;36282 -1;36319 -1;36587 -1;40405 -2;41637 -2;41692 -2;41833 -2;42334 -2;42560 -2;42620 -2;42785 -2;43067 -1;43138 -1;43166 -1;43280 -1;43367 -1;43395 -1;43423 -1;43469 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11482 B13440.72;35138 B13440.134;35343 B13440.89;35376 B13440.113;35580 B13440.90;35726 B13440.125;36282 B13440.91;36319 B13440.114;36587 B13440.92;40405 B13440.132;41637 B13440.93;41692 B13440.115;41833 B13440.94;42334 B13440.126;42560 B13440.95;42620 B13440.116;42785 B13440.96;40405 B13440.135;41637 B13440.97;41692 B13440.117;41833 B13440.98;42334 B13440.127;42560 B13440.99;42620 B13440.118;42785 B13440.100;43067 B13440.133;43138 B13440.101;43166 B13440.119;43280 B13440.102;43367 B13440.128;43395 B13440.103;43423 B13440.120;43469 B13440.104"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11487 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-365585) 16777216, degreeTerms% "11487 1;11493 -1;19803 -1;20758 -1;21301 -1;21478 -1;29492 -1;30237 -1;34196 -1;34594 -1;29504 -1;30239 -1;34198 -1;34595 -1;37698 -1;37818 -1;40695 -1;40836 -1;35346 -1;35582 -1;36285 -1;36590 -1;41639 -1;41835 -1;42562 -1;42787 -1;41641 -1;41837 -1;42564 -1;42789 -1;43139 -1;43281 -1;43396 -1;43470 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11493 B13440.72;19803 B13440.73;20758 B13440.74;21301 B13440.75;21478 B13440.76;29492 B13440.77;30237 B13440.78;34196 B13440.79;34594 B13440.80;29504 B13440.81;30239 B13440.82;34198 B13440.83;34595 B13440.84;37698 B13440.85;37818 B13440.136;40695 B13440.87;40836 B13440.88;35346 B13440.89;35582 B13440.90;36285 B13440.91;36590 B13440.92;41639 B13440.93;41835 B13440.94;42562 B13440.95;42787 B13440.96;41641 B13440.97;41837 B13440.98;42564 B13440.99;42789 B13440.100;43139 B13440.101;43281 B13440.102;43396 B13440.103;43470 B13440.104"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11487 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-105841) 4194304, degreeTerms% "11487 1;11492 -1;19832 -1;20758 -1;21336 -1;21478 -1;29542 -1;30237 -1;34251 -1;34594 -1;29549 -1;30239 -1;34252 -1;34595 -1;37732 -1;37818 -1;40732 -1;40836 -1;35378 -1;35582 -1;36323 -1;36590 -1;41693 -1;41835 -1;42621 -1;42787 -1;41695 -1;41837 -1;42623 -1;42789 -1;43167 -1;43281 -1;43424 -1;43470 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11492 B13440.72;19832 B13440.105;20758 B13440.74;21336 B13440.106;21478 B13440.76;29542 B13440.107;30237 B13440.78;34251 B13440.108;34594 B13440.80;29549 B13440.109;30239 B13440.82;34252 B13440.110;34595 B13440.84;37732 B13440.111;37818 B13440.136;40732 B13440.112;40836 B13440.88;35378 B13440.113;35582 B13440.90;36323 B13440.114;36590 B13440.92;41693 B13440.115;41835 B13440.94;42621 B13440.116;42787 B13440.96;41695 B13440.117;41837 B13440.98;42623 B13440.118;42789 B13440.100;43167 B13440.119;43281 B13440.102;43424 B13440.120;43470 B13440.104"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11487 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-457249) 16777216, degreeTerms% "11487 1;11491 -1;20861 -1;21301 -1;21336 -1;21478 -1;33832 -1;34196 -1;34251 -1;34594 -1;33833 -1;34198 -1;34252 -1;34595 -1;40551 -1;40695 -1;40732 -1;40836 -1;35731 -1;36285 -1;36323 -1;36590 -1;42335 -1;42562 -1;42621 -1;42787 -1;42337 -1;42564 -1;42623 -1;42789 -1;43368 -1;43396 -1;43424 -1;43470 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11491 B13440.72;20861 B13440.121;21301 B13440.75;21336 B13440.106;21478 B13440.76;33832 B13440.122;34196 B13440.79;34251 B13440.108;34594 B13440.80;33833 B13440.123;34198 B13440.83;34252 B13440.110;34595 B13440.84;40551 B13440.124;40695 B13440.87;40732 B13440.112;40836 B13440.88;35731 B13440.125;36285 B13440.91;36323 B13440.114;36590 B13440.92;42335 B13440.126;42562 B13440.95;42621 B13440.116;42787 B13440.96;42337 B13440.127;42564 B13440.99;42623 B13440.118;42789 B13440.100;43368 B13440.128;43396 B13440.103;43424 B13440.120;43470 B13440.104"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13472

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11487 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1436649) 67108864, degreeTerms% "11487 1;11490 -1;28920 -1;29492 -1;29542 -1;30237 -1;33832 -1;34196 -1;34251 -1;34594 -1;37497 -1;37698 -1;37732 -1;37818 -1;40551 -1;40695 -1;40732 -1;40836 -1;40380 -1;41639 -1;41693 -1;41835 -1;42335 -1;42562 -1;42621 -1;42787 -1;43068 -1;43139 -1;43167 -1;43281 -1;43368 -1;43396 -1;43424 -1;43470 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11490 B13440.72;28920 B13440.130;29492 B13440.77;29542 B13440.107;30237 B13440.78;33832 B13440.122;34196 B13440.79;34251 B13440.108;34594 B13440.80;37497 B13440.131;37698 B13440.85;37732 B13440.111;37818 B13440.136;40551 B13440.124;40695 B13440.87;40732 B13440.112;40836 B13440.88;40380 B13440.132;41639 B13440.93;41693 B13440.115;41835 B13440.94;42335 B13440.126;42562 B13440.95;42621 B13440.116;42787 B13440.96;43068 B13440.133;43139 B13440.101;43167 B13440.119;43281 B13440.102;43368 B13440.128;43396 B13440.103;43424 B13440.120;43470 B13440.104"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11487 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-785745) 67108864, degreeTerms% "11487 1;11489 -1;28931 -1;29504 -1;29549 -1;30239 -1;33833 -1;34198 -1;34252 -1;34595 -1;37497 -1;37698 -1;37732 -1;37818 -1;40551 -1;40695 -1;40732 -1;40836 -1;40407 -1;41641 -1;41695 -1;41837 -1;42337 -1;42564 -1;42623 -1;42789 -1;43068 -1;43139 -1;43167 -1;43281 -1;43368 -1;43396 -1;43424 -1;43470 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11489 B13440.72;28931 B13440.137;29504 B13440.81;29549 B13440.109;30239 B13440.82;33833 B13440.123;34198 B13440.83;34252 B13440.110;34595 B13440.84;37497 B13440.131;37698 B13440.85;37732 B13440.111;37818 B13440.136;40551 B13440.124;40695 B13440.87;40732 B13440.112;40836 B13440.88;40407 B13440.135;41641 B13440.97;41695 B13440.117;41837 B13440.98;42337 B13440.127;42564 B13440.99;42623 B13440.118;42789 B13440.100;43068 B13440.133;43139 B13440.101;43167 B13440.119;43281 B13440.102;43368 B13440.128;43396 B13440.103;43424 B13440.120;43470 B13440.104"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11487 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-883387) 67108864, degreeTerms% "11487 1;11488 -1;35140 -1;35346 -1;35378 -1;35582 -1;35731 -1;36285 -1;36323 -1;36590 -1;40380 -1;41639 -1;41693 -1;41835 -1;42335 -1;42562 -1;42621 -1;42787 -1;40407 -1;41641 -1;41695 -1;41837 -1;42337 -1;42564 -1;42623 -1;42789 -1;43068 -1;43139 -1;43167 -1;43281 -1;43368 -1;43396 -1;43424 -1;43470 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11488 B13440.72;35140 B13440.134;35346 B13440.89;35378 B13440.113;35582 B13440.90;35731 B13440.125;36285 B13440.91;36323 B13440.114;36590 B13440.92;40380 B13440.132;41639 B13440.93;41693 B13440.115;41835 B13440.94;42335 B13440.126;42562 B13440.95;42621 B13440.116;42787 B13440.96;40407 B13440.135;41641 B13440.97;41695 B13440.117;41837 B13440.98;42337 B13440.127;42564 B13440.99;42623 B13440.118;42789 B13440.100;43068 B13440.133;43139 B13440.101;43167 B13440.119;43281 B13440.102;43368 B13440.128;43396 B13440.103;43424 B13440.120;43470 B13440.104"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11494 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-750537) 67108864, degreeTerms% "11494 1;11499 -1;19804 -1;20759 -1;21302 -1;21479 -1;29506 -2;30240 -2;34199 -2;34596 -2;37711 -1;37819 -1;40696 -1;40837 -1;35344 -1;35581 -1;36283 -1;36589 -1;41640 -2;41836 -2;42563 -2;42788 -2;43140 -1;43282 -1;43397 -1;43471 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11499 B13440.72;19804 B13440.73;20759 B13440.74;21302 B13440.75;21479 B13440.76;29506 B13440.77;30240 B13440.78;34199 B13440.79;34596 B13440.80;29506 B13440.81;30240 B13440.82;34199 B13440.83;34596 B13440.84;37711 B13440.85;37819 B13440.86;40696 B13440.87;40837 B13440.88;35344 B13440.89;35581 B13440.90;36283 B13440.91;36589 B13440.92;41640 B13440.93;41836 B13440.94;42563 B13440.95;42788 B13440.96;41640 B13440.97;41836 B13440.98;42563 B13440.99;42788 B13440.100;43140 B13440.101;43282 B13440.102;43397 B13440.103;43471 B13440.104"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11494 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-111047) 8388608, degreeTerms% "11494 1;11498 -1;19833 -1;20759 -1;21337 -1;21479 -1;29550 -2;30240 -2;34253 -2;34596 -2;37739 -1;37819 -1;40733 -1;40837 -1;35377 -1;35581 -1;36322 -1;36589 -1;41694 -2;41836 -2;42622 -2;42788 -2;43168 -1;43282 -1;43425 -1;43471 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11498 B13440.72;19833 B13440.105;20759 B13440.74;21337 B13440.106;21479 B13440.76;29550 B13440.107;30240 B13440.78;34253 B13440.108;34596 B13440.80;29550 B13440.109;30240 B13440.82;34253 B13440.110;34596 B13440.84;37739 B13440.111;37819 B13440.86;40733 B13440.112;40837 B13440.88;35377 B13440.113;35581 B13440.90;36322 B13440.114;36589 B13440.92;41694 B13440.115;41836 B13440.94;42622 B13440.116;42788 B13440.96;41694 B13440.117;41836 B13440.98;42622 B13440.118;42788 B13440.100;43168 B13440.119;43282 B13440.102;43425 B13440.120;43471 B13440.104"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11494 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-31469) 2097152, degreeTerms% "11494 1;11497 -1;20862 -1;21302 -1;21337 -1;21479 -1;33834 -2;34199 -2;34253 -2;34596 -2;40552 -1;40696 -1;40733 -1;40837 -1;35730 -1;36283 -1;36322 -1;36589 -1;42336 -2;42563 -2;42622 -2;42788 -2;43369 -1;43397 -1;43425 -1;43471 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11497 B13440.72;20862 B13440.121;21302 B13440.75;21337 B13440.106;21479 B13440.76;33834 B13440.122;34199 B13440.79;34253 B13440.108;34596 B13440.80;33834 B13440.123;34199 B13440.83;34253 B13440.110;34596 B13440.84;40552 B13440.124;40696 B13440.87;40733 B13440.112;40837 B13440.88;35730 B13440.125;36283 B13440.91;36322 B13440.114;36589 B13440.92;42336 B13440.126;42563 B13440.95;42622 B13440.116;42788 B13440.96;42336 B13440.127;42563 B13440.99;42622 B13440.118;42788 B13440.100;43369 B13440.128;43397 B13440.103;43425 B13440.120;43471 B13440.104"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11494 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-165621) 33554432, degreeTerms% "11494 1;11496 -1;28932 -1;29506 -1;29550 -1;30240 -1;33834 -1;34199 -1;34253 -1;34596 -1;37503 -1;37711 -1;37739 -1;37819 -1;40552 -1;40696 -1;40733 -1;40837 -1;40394 -1;41640 -1;41694 -1;41836 -1;42336 -1;42563 -1;42622 -1;42788 -1;43069 -1;43140 -1;43168 -1;43282 -1;43369 -1;43397 -1;43425 -1;43471 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11496 B13440.129;28932 B13440.130;29506 B13440.77;29550 B13440.107;30240 B13440.78;33834 B13440.122;34199 B13440.79;34253 B13440.108;34596 B13440.80;37503 B13440.131;37711 B13440.85;37739 B13440.111;37819 B13440.86;40552 B13440.124;40696 B13440.87;40733 B13440.112;40837 B13440.88;40394 B13440.132;41640 B13440.93;41694 B13440.115;41836 B13440.94;42336 B13440.126;42563 B13440.95;42622 B13440.116;42788 B13440.96;43069 B13440.133;43140 B13440.101;43168 B13440.119;43282 B13440.102;43369 B13440.128;43397 B13440.103;43425 B13440.120;43471 B13440.104"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-165621) 33554432, degreeTerms% "11494 1;11496 -1;28932 -1;29506 -1;29550 -1;30240 -1;33834 -1;34199 -1;34253 -1;34596 -1;37503 -1;37711 -1;37739 -1;37819 -1;40552 -1;40696 -1;40733 -1;40837 -1;40394 -1;41640 -1;41694 -1;41836 -1;42336 -1;42563 -1;42622 -1;42788 -1;43069 -1;43140 -1;43168 -1;43282 -1;43369 -1;43397 -1;43425 -1;43471 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11494 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-94491) 16777216, degreeTerms% "11494 1;11495 -1;35139 -1;35344 -1;35377 -1;35581 -1;35730 -1;36283 -1;36322 -1;36589 -1;40394 -2;41640 -2;41694 -2;41836 -2;42336 -2;42563 -2;42622 -2;42788 -2;43069 -1;43140 -1;43168 -1;43282 -1;43369 -1;43397 -1;43425 -1;43471 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11495 B13440.72;35139 B13440.134;35344 B13440.89;35377 B13440.113;35581 B13440.90;35730 B13440.125;36283 B13440.91;36322 B13440.114;36589 B13440.92;40394 B13440.132;41640 B13440.93;41694 B13440.115;41836 B13440.94;42336 B13440.126;42563 B13440.95;42622 B13440.116;42788 B13440.96;40394 B13440.135;41640 B13440.97;41694 B13440.117;41836 B13440.98;42336 B13440.127;42563 B13440.99;42622 B13440.118;42788 B13440.100;43069 B13440.133;43140 B13440.101;43168 B13440.119;43282 B13440.102;43369 B13440.128;43397 B13440.103;43425 B13440.120;43471 B13440.104"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11500 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (69365) 33554432, degreeTerms% "11500 1;11504 -1;19806 -1;20760 -1;21304 -1;21480 -1;29508 -2;30241 -2;34200 -2;34597 -2;37713 -1;37820 -1;40697 -1;40838 -1;35347 -1;35583 -1;36286 -1;36591 -1;41642 -2;41838 -2;42565 -2;42790 -2;43141 -1;43283 -1;43401 -1;43472 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11504 B13440.138;19806 B13440.73;20760 B13440.74;21304 B13440.75;21480 B13440.76;29508 B13440.77;30241 B13440.78;34200 B13440.79;34597 B13440.80;29508 B13440.81;30241 B13440.82;34200 B13440.83;34597 B13440.84;37713 B13440.85;37820 B13440.86;40697 B13440.87;40838 B13440.88;35347 B13440.89;35583 B13440.90;36286 B13440.91;36591 B13440.92;41642 B13440.93;41838 B13440.94;42565 B13440.95;42790 B13440.96;41642 B13440.97;41838 B13440.98;42565 B13440.99;42790 B13440.100;43141 B13440.101;43283 B13440.102;43401 B13440.103;43472 B13440.104"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (69365) 33554432, degreeTerms% "11500 1;11504 -1;19806 -1;20760 -1;21304 -1;21480 -1;29508 -2;30241 -2;34200 -2;34597 -2;37713 -1;37820 -1;40697 -1;40838 -1;35347 -1;35583 -1;36286 -1;36591 -1;41642 -2;41838 -2;42565 -2;42790 -2;43141 -1;43283 -1;43401 -1;43472 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11500 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-280447) 33554432, degreeTerms% "11500 1;11503 -1;20858 -1;21304 -2;21480 -1;33835 -2;34200 -4;34597 -2;40553 -1;40697 -2;40838 -1;35727 -1;36286 -2;36591 -1;42338 -2;42565 -4;42790 -2;43370 -1;43401 -2;43472 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11503 B13440.72;20858 B13440.121;21304 B13440.75;21304 B13440.106;21480 B13440.76;33835 B13440.122;34200 B13440.79;34200 B13440.108;34597 B13440.80;33835 B13440.123;34200 B13440.83;34200 B13440.110;34597 B13440.84;40553 B13440.124;40697 B13440.87;40697 B13440.112;40838 B13440.88;35727 B13440.125;36286 B13440.91;36286 B13440.114;36591 B13440.92;42338 B13440.126;42565 B13440.95;42565 B13440.116;42790 B13440.96;42338 B13440.127;42565 B13440.99;42565 B13440.118;42790 B13440.100;43370 B13440.128;43401 B13440.103;43401 B13440.120;43472 B13440.104"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11500 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (401137) 67108864, degreeTerms% "11500 1;11502 -1;28933 -1;29508 -2;30241 -1;33835 -1;34200 -2;34597 -1;37504 -1;37713 -2;37820 -1;40553 -1;40697 -2;40838 -1;40406 -1;41642 -2;41838 -1;42338 -1;42565 -2;42790 -1;43070 -1;43141 -2;43283 -1;43370 -1;43401 -2;43472 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11502 B13440.129;28933 B13440.130;29508 B13440.77;29508 B13440.107;30241 B13440.78;33835 B13440.122;34200 B13440.79;34200 B13440.108;34597 B13440.80;37504 B13440.131;37713 B13440.85;37713 B13440.111;37820 B13440.86;40553 B13440.124;40697 B13440.87;40697 B13440.112;40838 B13440.88;40406 B13440.132;41642 B13440.93;41642 B13440.115;41838 B13440.94;42338 B13440.126;42565 B13440.95;42565 B13440.116;42790 B13440.96;43070 B13440.133;43141 B13440.101;43141 B13440.119;43283 B13440.102;43370 B13440.128;43401 B13440.103;43401 B13440.120;43472 B13440.104"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (401137) 67108864, degreeTerms% "11500 1;11502 -1;28933 -1;29508 -2;30241 -1;33835 -1;34200 -2;34597 -1;37504 -1;37713 -2;37820 -1;40553 -1;40697 -2;40838 -1;40406 -1;41642 -2;41838 -1;42338 -1;42565 -2;42790 -1;43070 -1;43141 -2;43283 -1;43370 -1;43401 -2;43472 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11500 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-19829) 8388608, degreeTerms% "11500 1;11501 -1;35141 -1;35347 -2;35583 -1;35727 -1;36286 -2;36591 -1;40406 -2;41642 -4;41838 -2;42338 -2;42565 -4;42790 -2;43070 -1;43141 -2;43283 -1;43370 -1;43401 -2;43472 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11501 B13440.72;35141 B13440.134;35347 B13440.89;35347 B13440.113;35583 B13440.90;35727 B13440.125;36286 B13440.91;36286 B13440.114;36591 B13440.92;40406 B13440.132;41642 B13440.93;41642 B13440.115;41838 B13440.94;42338 B13440.126;42565 B13440.95;42565 B13440.116;42790 B13440.96;40406 B13440.135;41642 B13440.97;41642 B13440.117;41838 B13440.98;42338 B13440.127;42565 B13440.99;42565 B13440.118;42790 B13440.100;43070 B13440.133;43141 B13440.101;43141 B13440.119;43283 B13440.102;43370 B13440.128;43401 B13440.103;43401 B13440.120;43472 B13440.104"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11505 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-123927) 67108864, degreeTerms% "11505 1;11511 -1;19807 -1;20761 -1;21307 -1;21481 -1;29507 -1;30242 -1;34201 -1;34598 -1;29509 -1;30244 -1;34202 -1;34599 -1;37712 -1;37822 -1;40698 -1;40840 -1;35349 -1;35585 -1;36290 -1;36594 -1;41643 -1;41840 -1;42566 -1;42792 -1;41645 -1;41842 -1;42568 -1;42794 -1;43142 -1;43284 -1;43402 -1;43473 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11511 B13440.72;19807 B13440.73;20761 B13440.74;21307 B13440.75;21481 B13440.76;29507 B13440.77;30242 B13440.78;34201 B13440.79;34598 B13440.80;29509 B13440.81;30244 B13440.82;34202 B13440.83;34599 B13440.84;37712 B13440.85;37822 B13440.86;40698 B13440.87;40840 B13440.88;35349 B13440.89;35585 B13440.90;36290 B13440.91;36594 B13440.92;41643 B13440.93;41840 B13440.94;42566 B13440.95;42792 B13440.96;41645 B13440.97;41842 B13440.98;42568 B13440.99;42794 B13440.100;43142 B13440.101;43284 B13440.102;43402 B13440.103;43473 B13440.104"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13488

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11505 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-12405) 67108864, degreeTerms% "11505 1;11510 -1;19814 -1;20761 -1;21313 -1;21481 -1;29497 -1;30242 -1;34212 -1;34598 -1;29518 -1;30244 -1;34233 -1;34599 -1;37703 -1;37822 -1;40715 -1;40840 -1;35369 -1;35585 -1;36311 -1;36594 -1;41665 -1;41840 -1;42590 -1;42792 -1;41684 -1;41842 -1;42611 -1;42794 -1;43150 -1;43284 -1;43411 -1;43473 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11510 B13440.72;19814 B13440.105;20761 B13440.74;21313 B13440.106;21481 B13440.76;29497 B13440.107;30242 B13440.78;34212 B13440.108;34598 B13440.80;29518 B13440.109;30244 B13440.82;34233 B13440.110;34599 B13440.84;37703 B13440.111;37822 B13440.86;40715 B13440.112;40840 B13440.88;35369 B13440.113;35585 B13440.90;36311 B13440.114;36594 B13440.92;41665 B13440.115;41840 B13440.94;42590 B13440.116;42792 B13440.96;41684 B13440.117;41842 B13440.98;42611 B13440.118;42794 B13440.100;43150 B13440.119;43284 B13440.102;43411 B13440.120;43473 B13440.104"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11505 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-56485) 67108864, degreeTerms% "11505 1;11509 -1;20863 -1;21307 -1;21313 -1;21481 -1;33836 -1;34201 -1;34212 -1;34598 -1;33837 -1;34202 -1;34233 -1;34599 -1;40554 -1;40698 -1;40715 -1;40840 -1;35733 -1;36290 -1;36311 -1;36594 -1;42339 -1;42566 -1;42590 -1;42792 -1;42341 -1;42568 -1;42611 -1;42794 -1;43371 -1;43402 -1;43411 -1;43473 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11509 B13440.72;20863 B13440.121;21307 B13440.75;21313 B13440.106;21481 B13440.76;33836 B13440.122;34201 B13440.79;34212 B13440.108;34598 B13440.80;33837 B13440.123;34202 B13440.83;34233 B13440.110;34599 B13440.84;40554 B13440.124;40698 B13440.87;40715 B13440.112;40840 B13440.88;35733 B13440.125;36290 B13440.91;36311 B13440.114;36594 B13440.92;42339 B13440.126;42566 B13440.95;42590 B13440.116;42792 B13440.96;42341 B13440.127;42568 B13440.99;42611 B13440.118;42794 B13440.100;43371 B13440.128;43402 B13440.103;43411 B13440.120;43473 B13440.104"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11505 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (49927) 8388608, degreeTerms% "11505 1;11508 -1;28924 -1;29507 -1;29497 -1;30242 -1;33836 -1;34201 -1;34212 -1;34598 -1;37500 -1;37712 -1;37703 -1;37822 -1;40554 -1;40698 -1;40715 -1;40840 -1;40381 -1;41643 -1;41665 -1;41840 -1;42339 -1;42566 -1;42590 -1;42792 -1;43071 -1;43142 -1;43150 -1;43284 -1;43371 -1;43402 -1;43411 -1;43473 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11508 B13440.72;28924 B13440.139;29507 B13440.77;29497 B13440.107;30242 B13440.78;33836 B13440.122;34201 B13440.79;34212 B13440.108;34598 B13440.80;37500 B13440.140;37712 B13440.85;37703 B13440.111;37822 B13440.86;40554 B13440.124;40698 B13440.87;40715 B13440.112;40840 B13440.88;40381 B13440.141;41643 B13440.93;41665 B13440.115;41840 B13440.94;42339 B13440.126;42566 B13440.95;42590 B13440.116;42792 B13440.96;43071 B13440.133;43142 B13440.101;43150 B13440.119;43284 B13440.102;43371 B13440.128;43402 B13440.103;43411 B13440.120;43473 B13440.104"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11505 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-128287) 67108864, degreeTerms% "11505 1;11507 -1;28934 -1;29509 -1;29518 -1;30244 -1;33837 -1;34202 -1;34233 -1;34599 -1;37500 -1;37712 -1;37703 -1;37822 -1;40554 -1;40698 -1;40715 -1;40840 -1;40408 -1;41645 -1;41684 -1;41842 -1;42341 -1;42568 -1;42611 -1;42794 -1;43071 -1;43142 -1;43150 -1;43284 -1;43371 -1;43402 -1;43411 -1;43473 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11507 B13440.72;28934 B13440.137;29509 B13440.81;29518 B13440.109;30244 B13440.82;33837 B13440.123;34202 B13440.83;34233 B13440.110;34599 B13440.84;37500 B13440.140;37712 B13440.85;37703 B13440.111;37822 B13440.86;40554 B13440.124;40698 B13440.87;40715 B13440.112;40840 B13440.88;40408 B13440.135;41645 B13440.97;41684 B13440.117;41842 B13440.98;42341 B13440.127;42568 B13440.99;42611 B13440.118;42794 B13440.100;43071 B13440.133;43142 B13440.101;43150 B13440.119;43284 B13440.102;43371 B13440.128;43402 B13440.103;43411 B13440.120;43473 B13440.104"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11505 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-499315) 67108864, degreeTerms% "11505 1;11506 -1;35143 -1;35349 -1;35369 -1;35585 -1;35733 -1;36290 -1;36311 -1;36594 -1;40381 -1;41643 -1;41665 -1;41840 -1;42339 -1;42566 -1;42590 -1;42792 -1;40408 -1;41645 -1;41684 -1;41842 -1;42341 -1;42568 -1;42611 -1;42794 -1;43071 -1;43142 -1;43150 -1;43284 -1;43371 -1;43402 -1;43411 -1;43473 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11506 B13440.72;35143 B13440.134;35349 B13440.89;35369 B13440.113;35585 B13440.90;35733 B13440.125;36290 B13440.91;36311 B13440.114;36594 B13440.92;40381 B13440.141;41643 B13440.93;41665 B13440.115;41840 B13440.94;42339 B13440.126;42566 B13440.95;42590 B13440.116;42792 B13440.96;40408 B13440.135;41645 B13440.97;41684 B13440.117;41842 B13440.98;42341 B13440.127;42568 B13440.99;42611 B13440.118;42794 B13440.100;43071 B13440.133;43142 B13440.101;43150 B13440.119;43284 B13440.102;43371 B13440.128;43402 B13440.103;43411 B13440.120;43473 B13440.104"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11512 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-546425) 33554432, degreeTerms% "11512 1;11517 -1;19808 -1;20762 -1;21308 -1;21482 -1;29510 -2;30245 -2;34203 -2;34600 -2;37714 -1;37823 -1;40699 -1;40841 -1;35348 -1;35584 -1;36289 -1;36593 -1;41644 -2;41841 -2;42567 -2;42793 -2;43143 -1;43285 -1;43403 -1;43474 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11517 B13440.72;19808 B13440.73;20762 B13440.74;21308 B13440.75;21482 B13440.76;29510 B13440.77;30245 B13440.78;34203 B13440.79;34600 B13440.80;29510 B13440.81;30245 B13440.82;34203 B13440.83;34600 B13440.84;37714 B13440.85;37823 B13440.86;40699 B13440.87;40841 B13440.88;35348 B13440.89;35584 B13440.90;36289 B13440.91;36593 B13440.92;41644 B13440.93;41841 B13440.94;42567 B13440.95;42793 B13440.96;41644 B13440.97;41841 B13440.98;42567 B13440.99;42793 B13440.100;43143 B13440.101;43285 B13440.102;43403 B13440.103;43474 B13440.104"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11512 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1746409) 67108864, degreeTerms% "11512 1;11516 -1;19822 -1;20762 -1;21322 -1;21482 -1;29535 -2;30245 -2;34242 -2;34600 -2;37726 -1;37823 -1;40725 -1;40841 -1;35355 -1;35584 -1;36295 -1;36593 -1;41675 -2;41841 -2;42601 -2;42793 -2;43160 -1;43285 -1;43419 -1;43474 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11516 B13440.72;19822 B13440.105;20762 B13440.74;21322 B13440.106;21482 B13440.76;29535 B13440.107;30245 B13440.78;34242 B13440.108;34600 B13440.80;29535 B13440.109;30245 B13440.82;34242 B13440.110;34600 B13440.84;37726 B13440.111;37823 B13440.86;40725 B13440.112;40841 B13440.88;35355 B13440.113;35584 B13440.90;36295 B13440.114;36593 B13440.92;41675 B13440.115;41841 B13440.94;42601 B13440.116;42793 B13440.96;41675 B13440.117;41841 B13440.98;42601 B13440.118;42793 B13440.100;43160 B13440.119;43285 B13440.102;43419 B13440.120;43474 B13440.104"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11512 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-552189) 67108864, degreeTerms% "11512 1;11515 -1;20864 -1;21308 -1;21322 -1;21482 -1;33838 -2;34203 -2;34242 -2;34600 -2;40555 -1;40699 -1;40725 -1;40841 -1;35732 -1;36289 -1;36295 -1;36593 -1;42340 -2;42567 -2;42601 -2;42793 -2;43372 -1;43403 -1;43419 -1;43474 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11515 B13440.72;20864 B13440.121;21308 B13440.75;21322 B13440.106;21482 B13440.76;33838 B13440.122;34203 B13440.79;34242 B13440.108;34600 B13440.80;33838 B13440.123;34203 B13440.83;34242 B13440.110;34600 B13440.84;40555 B13440.124;40699 B13440.87;40725 B13440.112;40841 B13440.88;35732 B13440.125;36289 B13440.91;36295 B13440.114;36593 B13440.92;42340 B13440.126;42567 B13440.95;42601 B13440.116;42793 B13440.96;42340 B13440.127;42567 B13440.99;42601 B13440.118;42793 B13440.100;43372 B13440.128;43403 B13440.103;43419 B13440.120;43474 B13440.104"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11512 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-306611) 33554432, degreeTerms% "11512 1;11514 -1;28935 -1;29510 -1;29535 -1;30245 -1;33838 -1;34203 -1;34242 -1;34600 -1;37505 -1;37714 -1;37726 -1;37823 -1;40555 -1;40699 -1;40725 -1;40841 -1;40395 -1;41644 -1;41675 -1;41841 -1;42340 -1;42567 -1;42601 -1;42793 -1;43072 -1;43143 -1;43160 -1;43285 -1;43372 -1;43403 -1;43419 -1;43474 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11514 B13440.129;28935 B13440.130;29510 B13440.77;29535 B13440.107;30245 B13440.78;33838 B13440.122;34203 B13440.79;34242 B13440.108;34600 B13440.80;37505 B13440.131;37714 B13440.85;37726 B13440.111;37823 B13440.86;40555 B13440.124;40699 B13440.87;40725 B13440.112;40841 B13440.88;40395 B13440.141;41644 B13440.93;41675 B13440.115;41841 B13440.94;42340 B13440.126;42567 B13440.95;42601 B13440.116;42793 B13440.96;43072 B13440.133;43143 B13440.101;43160 B13440.119;43285 B13440.102;43372 B13440.128;43403 B13440.103;43419 B13440.120;43474 B13440.104"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-306611) 33554432, degreeTerms% "11512 1;11514 -1;28935 -1;29510 -1;29535 -1;30245 -1;33838 -1;34203 -1;34242 -1;34600 -1;37505 -1;37714 -1;37726 -1;37823 -1;40555 -1;40699 -1;40725 -1;40841 -1;40395 -1;41644 -1;41675 -1;41841 -1;42340 -1;42567 -1;42601 -1;42793 -1;43072 -1;43143 -1;43160 -1;43285 -1;43372 -1;43403 -1;43419 -1;43474 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11512 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-335279) 33554432, degreeTerms% "11512 1;11513 -1;35142 -1;35348 -1;35355 -1;35584 -1;35732 -1;36289 -1;36295 -1;36593 -1;40395 -2;41644 -2;41675 -2;41841 -2;42340 -2;42567 -2;42601 -2;42793 -2;43072 -1;43143 -1;43160 -1;43285 -1;43372 -1;43403 -1;43419 -1;43474 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11513 B13440.72;35142 B13440.134;35348 B13440.89;35355 B13440.113;35584 B13440.90;35732 B13440.125;36289 B13440.91;36295 B13440.114;36593 B13440.92;40395 B13440.141;41644 B13440.93;41675 B13440.115;41841 B13440.94;42340 B13440.126;42567 B13440.95;42601 B13440.116;42793 B13440.96;40395 B13440.142;41644 B13440.97;41675 B13440.117;41841 B13440.98;42340 B13440.127;42567 B13440.99;42601 B13440.118;42793 B13440.100;43072 B13440.133;43143 B13440.101;43160 B13440.119;43285 B13440.102;43372 B13440.128;43403 B13440.103;43419 B13440.120;43474 B13440.104"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11518 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-112415) 16777216, degreeTerms% "11518 1;11524 -1;19809 -1;20763 -1;21305 -1;21483 -1;29511 -1;30246 -1;34204 -1;34601 -1;29513 -1;30247 -1;34206 -1;34602 -1;37715 -1;37824 -1;40701 -1;40843 -1;35350 -1;35586 -1;36288 -1;36596 -1;41646 -1;41843 -1;42570 -1;42796 -1;41647 -1;41844 -1;42571 -1;42797 -1;43146 -1;43288 -1;43404 -1;43475 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11524 B13440.72;19809 B13440.73;20763 B13440.74;21305 B13440.75;21483 B13440.76;29511 B13440.77;30246 B13440.78;34204 B13440.79;34601 B13440.80;29513 B13440.81;30247 B13440.82;34206 B13440.83;34602 B13440.84;37715 B13440.85;37824 B13440.86;40701 B13440.87;40843 B13440.88;35350 B13440.89;35586 B13440.90;36288 B13440.91;36596 B13440.92;41646 B13440.93;41843 B13440.94;42570 B13440.95;42796 B13440.96;41647 B13440.97;41844 B13440.98;42571 B13440.99;42797 B13440.100;43146 B13440.101;43288 B13440.102;43404 B13440.103;43475 B13440.104"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11518 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-571003) 67108864, degreeTerms% "11518 1;11523 -1;19834 -1;20763 -1;21334 -1;21483 -1;29551 -1;30246 -1;34254 -1;34601 -1;29553 -1;30247 -1;34256 -1;34602 -1;37740 -1;37824 -1;40735 -1;40843 -1;35379 -1;35586 -1;36321 -1;36596 -1;41696 -1;41843 -1;42625 -1;42796 -1;41697 -1;41844 -1;42626 -1;42797 -1;43171 -1;43288 -1;43426 -1;43475 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11523 B13440.72;19834 B13440.105;20763 B13440.74;21334 B13440.106;21483 B13440.76;29551 B13440.107;30246 B13440.78;34254 B13440.108;34601 B13440.80;29553 B13440.109;30247 B13440.82;34256 B13440.110;34602 B13440.84;37740 B13440.111;37824 B13440.86;40735 B13440.112;40843 B13440.88;35379 B13440.113;35586 B13440.90;36321 B13440.114;36596 B13440.92;41696 B13440.115;41843 B13440.94;42625 B13440.116;42796 B13440.96;41697 B13440.117;41844 B13440.98;42626 B13440.118;42797 B13440.100;43171 B13440.119;43288 B13440.102;43426 B13440.120;43475 B13440.104"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11518 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-247547) 67108864, degreeTerms% "11518 1;11522 -1;20859 -1;21305 -1;21334 -1;21483 -1;33839 -1;34204 -1;34254 -1;34601 -1;33841 -1;34206 -1;34256 -1;34602 -1;40557 -1;40701 -1;40735 -1;40843 -1;35729 -1;36288 -1;36321 -1;36596 -1;42343 -1;42570 -1;42625 -1;42796 -1;42344 -1;42571 -1;42626 -1;42797 -1;43373 -1;43404 -1;43426 -1;43475 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11522 B13440.72;20859 B13440.121;21305 B13440.75;21334 B13440.106;21483 B13440.76;33839 B13440.122;34204 B13440.79;34254 B13440.108;34601 B13440.80;33841 B13440.123;34206 B13440.83;34256 B13440.110;34602 B13440.84;40557 B13440.124;40701 B13440.87;40735 B13440.112;40843 B13440.88;35729 B13440.125;36288 B13440.91;36321 B13440.114;36596 B13440.92;42343 B13440.126;42570 B13440.95;42625 B13440.116;42796 B13440.96;42344 B13440.127;42571 B13440.99;42626 B13440.118;42797 B13440.100;43373 B13440.128;43404 B13440.103;43426 B13440.120;43475 B13440.104"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11518 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-655229) 67108864, degreeTerms% "11518 1;11521 -1;28936 -1;29511 -1;29551 -1;30246 -1;33839 -1;34204 -1;34254 -1;34601 -1;37506 -1;37715 -1;37740 -1;37824 -1;40557 -1;40701 -1;40735 -1;40843 -1;40371 -1;41646 -1;41696 -1;41843 -1;42343 -1;42570 -1;42625 -1;42796 -1;43075 -1;43146 -1;43171 -1;43288 -1;43373 -1;43404 -1;43426 -1;43475 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11521 B13440.72;28936 B13440.130;29511 B13440.77;29551 B13440.107;30246 B13440.78;33839 B13440.122;34204 B13440.79;34254 B13440.108;34601 B13440.80;37506 B13440.131;37715 B13440.85;37740 B13440.111;37824 B13440.86;40557 B13440.124;40701 B13440.87;40735 B13440.112;40843 B13440.88;40371 B13440.132;41646 B13440.93;41696 B13440.115;41843 B13440.94;42343 B13440.126;42570 B13440.95;42625 B13440.116;42796 B13440.96;43075 B13440.133;43146 B13440.101;43171 B13440.119;43288 B13440.102;43373 B13440.128;43404 B13440.103;43426 B13440.120;43475 B13440.104"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2046, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11518 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (95597) 16777216, degreeTerms% "11518 1;11520 -1;28938 -1;29513 -1;29553 -1;30247 -1;33841 -1;34206 -1;34256 -1;34602 -1;37506 -1;37715 -1;37740 -1;37824 -1;40557 -1;40701 -1;40735 -1;40843 -1;40403 -1;41647 -1;41697 -1;41844 -1;42344 -1;42571 -1;42626 -1;42797 -1;43075 -1;43146 -1;43171 -1;43288 -1;43373 -1;43404 -1;43426 -1;43475 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11520 B13440.72;28938 B13440.137;29513 B13440.81;29553 B13440.109;30247 B13440.82;33841 B13440.123;34206 B13440.83;34256 B13440.110;34602 B13440.84;37506 B13440.131;37715 B13440.85;37740 B13440.111;37824 B13440.86;40557 B13440.124;40701 B13440.87;40735 B13440.112;40843 B13440.88;40403 B13440.135;41647 B13440.97;41697 B13440.117;41844 B13440.98;42344 B13440.127;42571 B13440.99;42626 B13440.118;42797 B13440.100;43075 B13440.133;43146 B13440.101;43171 B13440.119;43288 B13440.102;43373 B13440.128;43404 B13440.103;43426 B13440.120;43475 B13440.104"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02046.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13488
end
