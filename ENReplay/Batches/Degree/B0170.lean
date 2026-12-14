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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10752
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783
public import ENReplay.Keys.P017
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P054
public import ENReplay.Keys.P056
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-289545) 16777216, degreeTerms% "08995 1;08996 -1;28128 -1;32578 -1;28753 -1;32822 -1;28768 -1;32840 -1;29980 -1;33920 -1;37027 -1;38208 -1;37173 -1;38781 -1;37191 -1;38783 -1;37537 -1;39820 -1;38369 -1;38420 -1;38983 -1;39074 -1;38985 -1;39076 -1;39842 -1;39879 -1;39929 -1;39990 -1;40071 -1;40176 -1;40073 -1;40178 -1;40251 -1;40327 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08996 B10752.17;28128 B10752.79;32578 B10752.34;28753 B10752.59;32822 B10752.35;28768 B10752.80;32840 B10752.36;29980 B10752.60;33920 B10752.37;37027 B10752.71;38208 B10752.38;37173 B10752.61;38781 B10752.39;37191 B10752.72;38783 B10752.40;37537 B10752.62;39820 B10752.41;38369 B10752.77;38420 B10752.42;38983 B10752.63;39074 B10752.43;38985 B10752.78;39076 B10752.44;39842 B10752.64;39879 B10752.45;39929 B10752.73;39990 B10752.46;40071 B10752.65;40176 B10752.47;40073 B10752.74;40178 B10752.48;40251 B10752.66;40327 B10752.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09002 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-333329) 33554432, degreeTerms% "09002 1;09007 -1;17837 -1;19698 -2;21011 -1;22867 -1;26947 -2;30845 -1;23100 -1;27160 -2;31123 -1;30686 -1;36937 -2;37994 -1;32580 -1;32846 -2;33926 -1;38209 -1;38784 -2;39821 -1;38422 -1;39078 -2;39881 -1;39991 -1;40179 -2;40328 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09007 B10752.17;17837 B10752.18;19698 B10752.19;19698 B10752.20;21011 B10752.21;22867 B10752.22;26947 B10752.23;26947 B10752.24;30845 B10752.25;23100 B10752.26;27160 B10752.27;27160 B10752.28;31123 B10752.29;30686 B10752.30;36937 B10752.31;36937 B10752.32;37994 B10752.33;32580 B10752.34;32846 B10752.35;32846 B10752.36;33926 B10752.37;38209 B10752.38;38784 B10752.39;38784 B10752.40;39821 B10752.41;38422 B10752.42;39078 B10752.43;39078 B10752.44;39881 B10752.45;39991 B10752.46;40179 B10752.47;40179 B10752.48;40328 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09002 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2712499) 67108864, degreeTerms% "09002 1;09006 -1;18606 -1;19698 -1;20413 -1;21011 -1;26476 -1;26947 -1;29000 -1;30845 -1;26803 -1;27160 -1;30955 -1;31123 -1;36836 -1;36937 -1;37945 -1;37994 -1;28769 -1;32846 -1;29982 -1;33926 -1;37199 -1;38784 -1;37543 -1;39821 -1;38987 -1;39078 -1;39844 -1;39881 -1;40074 -1;40179 -1;40252 -1;40328 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09006 B10752.50;18606 B10752.51;19698 B10752.19;20413 B10752.52;21011 B10752.21;26476 B10752.53;26947 B10752.23;29000 B10752.54;30845 B10752.25;26803 B10752.55;27160 B10752.27;30955 B10752.56;31123 B10752.29;36836 B10752.57;36937 B10752.31;37945 B10752.58;37994 B10752.33;28769 B10752.59;32846 B10752.35;29982 B10752.60;33926 B10752.37;37199 B10752.61;38784 B10752.39;37543 B10752.62;39821 B10752.41;38987 B10752.63;39078 B10752.43;39844 B10752.64;39881 B10752.45;40074 B10752.65;40179 B10752.47;40252 B10752.66;40328 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2712499) 67108864, degreeTerms% "09002 1;09006 -1;18606 -1;19698 -1;20413 -1;21011 -1;26476 -1;26947 -1;29000 -1;30845 -1;26803 -1;27160 -1;30955 -1;31123 -1;36836 -1;36937 -1;37945 -1;37994 -1;28769 -1;32846 -1;29982 -1;33926 -1;37199 -1;38784 -1;37543 -1;39821 -1;38987 -1;39078 -1;39844 -1;39881 -1;40074 -1;40179 -1;40252 -1;40328 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09002 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (376033) 16777216, degreeTerms% "09002 1;09005 -1;22514 -1;22867 -1;26476 -2;26947 -2;29000 -1;30845 -1;30342 -1;30686 -1;36836 -2;36937 -2;37945 -1;37994 -1;37033 -1;38209 -1;37199 -2;38784 -2;37543 -1;39821 -1;39930 -1;39991 -1;40074 -2;40179 -2;40252 -1;40328 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09005 B10752.17;22514 B10752.67;22867 B10752.22;26476 B10752.53;26947 B10752.23;26476 B10752.68;26947 B10752.24;29000 B10752.54;30845 B10752.25;30342 B10752.69;30686 B10752.30;36836 B10752.57;36937 B10752.31;36836 B10752.70;36937 B10752.32;37945 B10752.58;37994 B10752.33;37033 B10752.71;38209 B10752.38;37199 B10752.61;38784 B10752.39;37199 B10752.72;38784 B10752.40;37543 B10752.62;39821 B10752.41;39930 B10752.73;39991 B10752.46;40074 B10752.65;40179 B10752.47;40074 B10752.74;40179 B10752.48;40252 B10752.66;40328 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09002 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (275091) 33554432, degreeTerms% "09002 1;09004 -1;22594 -1;23100 -1;26803 -2;27160 -2;30955 -1;31123 -1;30342 -1;30686 -1;36836 -2;36937 -2;37945 -1;37994 -1;38371 -1;38422 -1;38987 -2;39078 -2;39844 -1;39881 -1;39930 -1;39991 -1;40074 -2;40179 -2;40252 -1;40328 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09004 B10752.17;22594 B10752.75;23100 B10752.26;26803 B10752.55;27160 B10752.27;26803 B10752.76;27160 B10752.28;30955 B10752.56;31123 B10752.29;30342 B10752.69;30686 B10752.30;36836 B10752.57;36937 B10752.31;36836 B10752.70;36937 B10752.32;37945 B10752.58;37994 B10752.33;38371 B10752.77;38422 B10752.42;38987 B10752.63;39078 B10752.43;38987 B10752.78;39078 B10752.44;39844 B10752.64;39881 B10752.45;39930 B10752.73;39991 B10752.46;40074 B10752.65;40179 B10752.47;40074 B10752.74;40179 B10752.48;40252 B10752.66;40328 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09002 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (16931) 33554432, degreeTerms% "09002 1;09003 -1;28129 -1;32580 -1;28769 -2;32846 -2;29982 -1;33926 -1;37033 -1;38209 -1;37199 -2;38784 -2;37543 -1;39821 -1;38371 -1;38422 -1;38987 -2;39078 -2;39844 -1;39881 -1;39930 -1;39991 -1;40074 -2;40179 -2;40252 -1;40328 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09003 B10752.17;28129 B10752.79;32580 B10752.34;28769 B10752.59;32846 B10752.35;28769 B10752.80;32846 B10752.36;29982 B10752.60;33926 B10752.37;37033 B10752.71;38209 B10752.38;37199 B10752.61;38784 B10752.39;37199 B10752.72;38784 B10752.40;37543 B10752.62;39821 B10752.41;38371 B10752.77;38422 B10752.42;38987 B10752.63;39078 B10752.43;38987 B10752.78;39078 B10752.44;39844 B10752.64;39881 B10752.45;39930 B10752.73;39991 B10752.46;40074 B10752.65;40179 B10752.47;40074 B10752.74;40179 B10752.48;40252 B10752.66;40328 B10752.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09008 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-10241) 67108864, degreeTerms% "09008 1;09013 -1;17839 -1;19699 -2;21012 -1;22870 -1;26948 -2;30846 -1;23103 -1;27161 -2;31124 -1;30691 -1;36938 -2;37995 -1;32556 -1;32783 -2;33883 -1;38212 -1;38757 -2;39807 -1;38425 -1;39082 -2;39883 -1;39992 -1;40180 -2;40329 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09013 B10752.17;17839 B10752.18;19699 B10752.19;19699 B10752.20;21012 B10752.21;22870 B10752.22;26948 B10752.23;26948 B10752.24;30846 B10752.25;23103 B10752.26;27161 B10752.27;27161 B10752.28;31124 B10752.29;30691 B10752.30;36938 B10752.31;36938 B10752.32;37995 B10752.33;32556 B10752.34;32783 B10752.35;32783 B10752.36;33883 B10752.37;38212 B10752.38;38757 B10752.107;38757 B10752.108;39807 B10752.109;38425 B10752.42;39082 B10752.43;39082 B10752.44;39883 B10752.45;39992 B10752.46;40180 B10752.47;40180 B10752.48;40329 B10752.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09008 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (89327) 67108864, degreeTerms% "09008 1;09012 -1;18573 -1;19699 -1;20390 -1;21012 -1;26477 -1;26948 -1;28963 -1;30846 -1;26805 -1;27161 -1;30956 -1;31124 -1;36837 -1;36938 -1;37946 -1;37995 -1;28717 -1;32783 -1;29947 -1;33883 -1;37136 -1;38757 -1;37516 -1;39807 -1;38991 -1;39082 -1;39846 -1;39883 -1;40075 -1;40180 -1;40253 -1;40329 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09012 B10752.50;18573 B10752.51;19699 B10752.19;20390 B10752.52;21012 B10752.21;26477 B10752.53;26948 B10752.23;28963 B10752.54;30846 B10752.25;26805 B10752.55;27161 B10752.27;30956 B10752.56;31124 B10752.29;36837 B10752.57;36938 B10752.31;37946 B10752.58;37995 B10752.33;28717 B10752.59;32783 B10752.35;29947 B10752.60;33883 B10752.37;37136 B10752.61;38757 B10752.107;37516 B10752.62;39807 B10752.109;38991 B10752.63;39082 B10752.43;39846 B10752.64;39883 B10752.45;40075 B10752.65;40180 B10752.47;40253 B10752.66;40329 B10752.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (89327) 67108864, degreeTerms% "09008 1;09012 -1;18573 -1;19699 -1;20390 -1;21012 -1;26477 -1;26948 -1;28963 -1;30846 -1;26805 -1;27161 -1;30956 -1;31124 -1;36837 -1;36938 -1;37946 -1;37995 -1;28717 -1;32783 -1;29947 -1;33883 -1;37136 -1;38757 -1;37516 -1;39807 -1;38991 -1;39082 -1;39846 -1;39883 -1;40075 -1;40180 -1;40253 -1;40329 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09008 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-371135) 67108864, degreeTerms% "09008 1;09011 -1;22516 -1;22870 -1;26477 -2;26948 -2;28963 -1;30846 -1;30347 -1;30691 -1;36837 -2;36938 -2;37946 -1;37995 -1;37013 -1;38212 -1;37136 -2;38757 -2;37516 -1;39807 -1;39931 -1;39992 -1;40075 -2;40180 -2;40253 -1;40329 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09011 B10752.17;22516 B10752.67;22870 B10752.22;26477 B10752.53;26948 B10752.23;26477 B10752.68;26948 B10752.24;28963 B10752.54;30846 B10752.25;30347 B10752.69;30691 B10752.30;36837 B10752.57;36938 B10752.31;36837 B10752.70;36938 B10752.32;37946 B10752.58;37995 B10752.33;37013 B10752.71;38212 B10752.38;37136 B10752.61;38757 B10752.107;37136 B10752.72;38757 B10752.108;37516 B10752.62;39807 B10752.109;39931 B10752.73;39992 B10752.46;40075 B10752.65;40180 B10752.47;40075 B10752.74;40180 B10752.48;40253 B10752.66;40329 B10752.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09008 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-65833) 67108864, degreeTerms% "09008 1;09010 -1;22597 -1;23103 -1;26805 -2;27161 -2;30956 -1;31124 -1;30347 -1;30691 -1;36837 -2;36938 -2;37946 -1;37995 -1;38374 -1;38425 -1;38991 -2;39082 -2;39846 -1;39883 -1;39931 -1;39992 -1;40075 -2;40180 -2;40253 -1;40329 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09010 B10752.17;22597 B10752.75;23103 B10752.26;26805 B10752.55;27161 B10752.27;26805 B10752.76;27161 B10752.28;30956 B10752.56;31124 B10752.29;30347 B10752.69;30691 B10752.30;36837 B10752.57;36938 B10752.31;36837 B10752.70;36938 B10752.32;37946 B10752.58;37995 B10752.33;38374 B10752.77;38425 B10752.42;38991 B10752.63;39082 B10752.43;38991 B10752.78;39082 B10752.44;39846 B10752.64;39883 B10752.45;39931 B10752.73;39992 B10752.46;40075 B10752.65;40180 B10752.47;40075 B10752.74;40180 B10752.48;40253 B10752.66;40329 B10752.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09008 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (185213) 33554432, degreeTerms% "09008 1;09009 -1;28105 -1;32556 -1;28717 -2;32783 -2;29947 -1;33883 -1;37013 -1;38212 -1;37136 -2;38757 -2;37516 -1;39807 -1;38374 -1;38425 -1;38991 -2;39082 -2;39846 -1;39883 -1;39931 -1;39992 -1;40075 -2;40180 -2;40253 -1;40329 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09009 B10752.17;28105 B10752.79;32556 B10752.34;28717 B10752.59;32783 B10752.35;28717 B10752.80;32783 B10752.36;29947 B10752.60;33883 B10752.37;37013 B10752.71;38212 B10752.38;37136 B10752.61;38757 B10752.107;37136 B10752.72;38757 B10752.108;37516 B10752.62;39807 B10752.109;38374 B10752.77;38425 B10752.42;38991 B10752.63;39082 B10752.43;38991 B10752.78;39082 B10752.44;39846 B10752.64;39883 B10752.45;39931 B10752.73;39992 B10752.46;40075 B10752.65;40180 B10752.47;40075 B10752.74;40180 B10752.48;40253 B10752.66;40329 B10752.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09014 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2849565) 67108864, degreeTerms% "09014 1;09020 -1;17840 -1;19700 -1;19703 -1;21013 -1;22868 -1;26949 -1;26952 -1;30847 -1;23104 -1;27164 -1;27166 -1;31127 -1;30687 -1;36939 -1;36941 -1;37996 -1;32572 -1;32813 -1;32834 -1;33913 -1;38213 -1;38781 -1;38788 -1;39820 -1;38427 -1;39084 -1;39086 -1;39885 -1;39993 -1;40181 -1;40183 -1;40330 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09020 B10752.17;17840 B10752.18;19700 B10752.19;19703 B10752.20;21013 B10752.21;22868 B10752.22;26949 B10752.23;26952 B10752.24;30847 B10752.25;23104 B10752.26;27164 B10752.27;27166 B10752.28;31127 B10752.29;30687 B10752.30;36939 B10752.31;36941 B10752.32;37996 B10752.33;32572 B10752.34;32813 B10752.35;32834 B10752.36;33913 B10752.37;38213 B10752.38;38781 B10752.107;38788 B10752.40;39820 B10752.109;38427 B10752.42;39084 B10752.43;39086 B10752.44;39885 B10752.45;39993 B10752.46;40181 B10752.47;40183 B10752.48;40330 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09014 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2276443) 67108864, degreeTerms% "09014 1;09019 -1;18581 -1;19700 -1;20404 -1;21013 -1;26477 -1;26949 -1;28983 -1;30847 -1;26806 -1;27164 -1;30958 -1;31127 -1;36837 -1;36939 -1;37948 -1;37996 -1;28736 -1;32813 -1;29974 -1;33913 -1;37166 -1;38781 -1;37534 -1;39820 -1;38993 -1;39084 -1;39848 -1;39885 -1;40076 -1;40181 -1;40254 -1;40330 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09019 B10752.17;18581 B10752.51;19700 B10752.19;20404 B10752.52;21013 B10752.21;26477 B10752.97;26949 B10752.23;28983 B10752.54;30847 B10752.25;26806 B10752.55;27164 B10752.27;30958 B10752.56;31127 B10752.29;36837 B10752.98;36939 B10752.31;37948 B10752.58;37996 B10752.33;28736 B10752.59;32813 B10752.35;29974 B10752.60;33913 B10752.37;37166 B10752.61;38781 B10752.107;37534 B10752.62;39820 B10752.109;38993 B10752.63;39084 B10752.43;39848 B10752.64;39885 B10752.45;40076 B10752.65;40181 B10752.47;40254 B10752.66;40330 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09014 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-937623) 33554432, degreeTerms% "09014 1;09018 -1;18607 -1;19703 -1;20404 -1;21013 -1;26479 -1;26952 -1;28983 -1;30847 -1;26810 -1;27166 -1;30958 -1;31127 -1;36839 -1;36941 -1;37948 -1;37996 -1;28762 -1;32834 -1;29974 -1;33913 -1;37187 -1;38788 -1;37534 -1;39820 -1;38995 -1;39086 -1;39848 -1;39885 -1;40078 -1;40183 -1;40254 -1;40330 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09018 B10752.17;18607 B10752.99;19703 B10752.20;20404 B10752.52;21013 B10752.21;26479 B10752.68;26952 B10752.24;28983 B10752.54;30847 B10752.25;26810 B10752.76;27166 B10752.28;30958 B10752.56;31127 B10752.29;36839 B10752.70;36941 B10752.32;37948 B10752.58;37996 B10752.33;28762 B10752.80;32834 B10752.36;29974 B10752.60;33913 B10752.37;37187 B10752.72;38788 B10752.40;37534 B10752.62;39820 B10752.109;38995 B10752.78;39086 B10752.44;39848 B10752.64;39885 B10752.45;40078 B10752.74;40183 B10752.48;40254 B10752.66;40330 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10896

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09014 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-41883) 2097152, degreeTerms% "09014 1;09017 -1;22510 -1;22868 -1;26477 -1;26949 -1;26479 -1;26952 -1;28983 -1;30847 -1;30343 -1;30687 -1;36837 -1;36939 -1;36839 -1;36941 -1;37948 -1;37996 -1;37023 -1;38213 -1;37166 -1;38781 -1;37187 -1;38788 -1;37534 -1;39820 -1;39932 -1;39993 -1;40076 -1;40181 -1;40078 -1;40183 -1;40254 -1;40330 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09017 B10752.17;22510 B10752.128;22868 B10752.22;26477 B10752.97;26949 B10752.23;26479 B10752.68;26952 B10752.24;28983 B10752.54;30847 B10752.25;30343 B10752.69;30687 B10752.30;36837 B10752.98;36939 B10752.31;36839 B10752.70;36941 B10752.32;37948 B10752.58;37996 B10752.33;37023 B10752.129;38213 B10752.38;37166 B10752.61;38781 B10752.107;37187 B10752.72;38788 B10752.40;37534 B10752.62;39820 B10752.109;39932 B10752.73;39993 B10752.46;40076 B10752.65;40181 B10752.47;40078 B10752.74;40183 B10752.48;40254 B10752.66;40330 B10752.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09014 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-50537) 4194304, degreeTerms% "09014 1;09016 -1;22598 -1;23104 -1;26806 -1;27164 -1;26810 -1;27166 -1;30958 -1;31127 -1;30343 -1;30687 -1;36837 -1;36939 -1;36839 -1;36941 -1;37948 -1;37996 -1;38376 -1;38427 -1;38993 -1;39084 -1;38995 -1;39086 -1;39848 -1;39885 -1;39932 -1;39993 -1;40076 -1;40181 -1;40078 -1;40183 -1;40254 -1;40330 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09016 B10752.17;22598 B10752.75;23104 B10752.26;26806 B10752.55;27164 B10752.27;26810 B10752.76;27166 B10752.28;30958 B10752.56;31127 B10752.29;30343 B10752.69;30687 B10752.30;36837 B10752.98;36939 B10752.31;36839 B10752.70;36941 B10752.32;37948 B10752.58;37996 B10752.33;38376 B10752.77;38427 B10752.42;38993 B10752.63;39084 B10752.43;38995 B10752.78;39086 B10752.44;39848 B10752.64;39885 B10752.45;39932 B10752.73;39993 B10752.46;40076 B10752.65;40181 B10752.47;40078 B10752.74;40183 B10752.48;40254 B10752.66;40330 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09014 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-645941) 16777216, degreeTerms% "09014 1;09015 -1;28121 -1;32572 -1;28736 -1;32813 -1;28762 -1;32834 -1;29974 -1;33913 -1;37023 -1;38213 -1;37166 -1;38781 -1;37187 -1;38788 -1;37534 -1;39820 -1;38376 -1;38427 -1;38993 -1;39084 -1;38995 -1;39086 -1;39848 -1;39885 -1;39932 -1;39993 -1;40076 -1;40181 -1;40078 -1;40183 -1;40254 -1;40330 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09015 B10752.17;28121 B10752.79;32572 B10752.34;28736 B10752.59;32813 B10752.35;28762 B10752.80;32834 B10752.36;29974 B10752.60;33913 B10752.37;37023 B10752.129;38213 B10752.38;37166 B10752.61;38781 B10752.107;37187 B10752.72;38788 B10752.40;37534 B10752.62;39820 B10752.109;38376 B10752.77;38427 B10752.42;38993 B10752.63;39084 B10752.43;38995 B10752.78;39086 B10752.44;39848 B10752.64;39885 B10752.45;39932 B10752.73;39993 B10752.46;40076 B10752.65;40181 B10752.47;40078 B10752.74;40183 B10752.48;40254 B10752.66;40330 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09021 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-980199) 67108864, degreeTerms% "09021 1;09027 -1;17841 -1;19701 -1;19704 -1;21014 -1;22871 -1;26951 -1;26953 -1;30848 -1;23101 -1;27162 -1;27165 -1;31126 -1;30689 -1;36940 -1;36942 -1;37997 -1;32577 -1;32821 -1;32839 -1;33919 -1;38214 -1;38787 -1;38789 -1;39823 -1;38426 -1;39083 -1;39085 -1;39884 -1;39994 -1;40182 -1;40184 -1;40331 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09027 B10752.17;17841 B10752.18;19701 B10752.19;19704 B10752.20;21014 B10752.21;22871 B10752.22;26951 B10752.23;26953 B10752.24;30848 B10752.25;23101 B10752.26;27162 B10752.27;27165 B10752.28;31126 B10752.29;30689 B10752.30;36940 B10752.31;36942 B10752.32;37997 B10752.33;32577 B10752.34;32821 B10752.35;32839 B10752.36;33919 B10752.37;38214 B10752.38;38787 B10752.107;38789 B10752.40;39823 B10752.109;38426 B10752.42;39083 B10752.43;39085 B10752.44;39884 B10752.45;39994 B10752.46;40182 B10752.47;40184 B10752.48;40331 B10752.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09021 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1773387) 67108864, degreeTerms% "09021 1;09026 -1;18588 -1;19701 -1;20410 -1;21014 -1;26478 -1;26951 -1;28995 -1;30848 -1;26804 -1;27162 -1;30957 -1;31126 -1;36838 -1;36940 -1;37949 -1;37997 -1;28751 -1;32821 -1;29979 -1;33919 -1;37174 -1;38787 -1;37538 -1;39823 -1;38992 -1;39083 -1;39847 -1;39884 -1;40077 -1;40182 -1;40255 -1;40331 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09026 B10752.17;18588 B10752.51;19701 B10752.19;20410 B10752.52;21014 B10752.21;26478 B10752.97;26951 B10752.23;28995 B10752.54;30848 B10752.25;26804 B10752.55;27162 B10752.27;30957 B10752.56;31126 B10752.29;36838 B10752.98;36940 B10752.31;37949 B10752.58;37997 B10752.33;28751 B10752.59;32821 B10752.35;29979 B10752.60;33919 B10752.37;37174 B10752.61;38787 B10752.107;37538 B10752.62;39823 B10752.109;38992 B10752.63;39083 B10752.43;39847 B10752.64;39884 B10752.45;40077 B10752.65;40182 B10752.47;40255 B10752.66;40331 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09021 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-508625) 33554432, degreeTerms% "09021 1;09025 -1;18608 -1;19704 -1;20410 -1;21014 -1;26480 -1;26953 -1;28995 -1;30848 -1;26808 -1;27165 -1;30957 -1;31126 -1;36840 -1;36942 -1;37949 -1;37997 -1;28766 -1;32839 -1;29979 -1;33919 -1;37192 -1;38789 -1;37538 -1;39823 -1;38994 -1;39085 -1;39847 -1;39884 -1;40079 -1;40184 -1;40255 -1;40331 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09025 B10752.17;18608 B10752.99;19704 B10752.20;20410 B10752.52;21014 B10752.21;26480 B10752.68;26953 B10752.24;28995 B10752.54;30848 B10752.25;26808 B10752.76;27165 B10752.28;30957 B10752.56;31126 B10752.29;36840 B10752.70;36942 B10752.32;37949 B10752.58;37997 B10752.33;28766 B10752.80;32839 B10752.36;29979 B10752.60;33919 B10752.37;37192 B10752.72;38789 B10752.40;37538 B10752.62;39823 B10752.109;38994 B10752.78;39085 B10752.44;39847 B10752.64;39884 B10752.45;40079 B10752.74;40184 B10752.48;40255 B10752.66;40331 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09021 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-388125) 16777216, degreeTerms% "09021 1;09024 -1;22517 -1;22871 -1;26478 -1;26951 -1;26480 -1;26953 -1;28995 -1;30848 -1;30345 -1;30689 -1;36838 -1;36940 -1;36840 -1;36942 -1;37949 -1;37997 -1;37028 -1;38214 -1;37174 -1;38787 -1;37192 -1;38789 -1;37538 -1;39823 -1;39933 -1;39994 -1;40077 -1;40182 -1;40079 -1;40184 -1;40255 -1;40331 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09024 B10752.17;22517 B10752.67;22871 B10752.22;26478 B10752.97;26951 B10752.23;26480 B10752.68;26953 B10752.24;28995 B10752.54;30848 B10752.25;30345 B10752.69;30689 B10752.30;36838 B10752.98;36940 B10752.31;36840 B10752.70;36942 B10752.32;37949 B10752.58;37997 B10752.33;37028 B10752.71;38214 B10752.38;37174 B10752.61;38787 B10752.107;37192 B10752.72;38789 B10752.40;37538 B10752.62;39823 B10752.109;39933 B10752.73;39994 B10752.46;40077 B10752.65;40182 B10752.47;40079 B10752.74;40184 B10752.48;40255 B10752.66;40331 B10752.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09021 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-890111) 67108864, degreeTerms% "09021 1;09023 -1;22595 -1;23101 -1;26804 -1;27162 -1;26808 -1;27165 -1;30957 -1;31126 -1;30345 -1;30689 -1;36838 -1;36940 -1;36840 -1;36942 -1;37949 -1;37997 -1;38375 -1;38426 -1;38992 -1;39083 -1;38994 -1;39085 -1;39847 -1;39884 -1;39933 -1;39994 -1;40077 -1;40182 -1;40079 -1;40184 -1;40255 -1;40331 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09023 B10752.17;22595 B10752.75;23101 B10752.26;26804 B10752.55;27162 B10752.27;26808 B10752.76;27165 B10752.28;30957 B10752.56;31126 B10752.29;30345 B10752.69;30689 B10752.30;36838 B10752.98;36940 B10752.31;36840 B10752.70;36942 B10752.32;37949 B10752.58;37997 B10752.33;38375 B10752.77;38426 B10752.42;38992 B10752.63;39083 B10752.43;38994 B10752.78;39085 B10752.44;39847 B10752.64;39884 B10752.45;39933 B10752.73;39994 B10752.46;40077 B10752.65;40182 B10752.47;40079 B10752.74;40184 B10752.48;40255 B10752.66;40331 B10752.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09021 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1033277) 67108864, degreeTerms% "09021 1;09022 -1;28126 -1;32577 -1;28751 -1;32821 -1;28766 -1;32839 -1;29979 -1;33919 -1;37028 -1;38214 -1;37174 -1;38787 -1;37192 -1;38789 -1;37538 -1;39823 -1;38375 -1;38426 -1;38992 -1;39083 -1;38994 -1;39085 -1;39847 -1;39884 -1;39933 -1;39994 -1;40077 -1;40182 -1;40079 -1;40184 -1;40255 -1;40331 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09022 B10752.17;28126 B10752.79;32577 B10752.34;28751 B10752.59;32821 B10752.35;28766 B10752.80;32839 B10752.36;29979 B10752.60;33919 B10752.37;37028 B10752.71;38214 B10752.38;37174 B10752.61;38787 B10752.107;37192 B10752.72;38789 B10752.40;37538 B10752.62;39823 B10752.109;38375 B10752.77;38426 B10752.42;38992 B10752.63;39083 B10752.43;38994 B10752.78;39085 B10752.44;39847 B10752.64;39884 B10752.45;39933 B10752.73;39994 B10752.46;40077 B10752.65;40182 B10752.47;40079 B10752.74;40184 B10752.48;40255 B10752.66;40331 B10752.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03277 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-206605) 33554432, degreeTerms% "03277 1;03279 -1;09033 -1;10730 -2;11609 -1;13392 -1;14054 -2;14401 -1;14030 -1;14884 -2;15262 -1;15424 -1;15511 -2;15701 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03279 B10752.0;09033 B10752.96;10730 B10752.106;10730 B10752.95;11609 B10752.92;13392 B10752.102;14054 B10752.86;14054 B10752.87;14401 B10752.130;14030 B10752.9;14884 B10752.10;14884 B10752.11;15262 B10752.12;15424 B10752.105;15511 B10752.14;15511 B10752.15;15701 B10752.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03277 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-306165) 67108864, degreeTerms% "03277 1;03283 -1;06814 -1;10730 -1;08139 -1;11609 -1;10729 -1;14054 -1;11608 -1;14401 -1;13191 -1;14884 -1;14540 -1;15262 -1;14881 -1;15511 -1;15261 -1;15701 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03283 B10752.125;06814 B10752.89;08139 B10752.90;10729 B10752.100;11608 B10752.131;10730 B10752.106;11609 B10752.92;14054 B10752.86;14401 B10752.130;13191 B10752.2;14540 B10752.4;14881 B10752.103;15261 B10752.8;14884 B10752.10;15262 B10752.12;15511 B10752.14;15701 B10752.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-306165) 67108864, degreeTerms% "03277 1;03283 -1;06814 -1;10730 -1;08139 -1;11609 -1;10729 -1;14054 -1;11608 -1;14401 -1;13191 -1;14884 -1;14540 -1;15262 -1;14881 -1;15511 -1;15261 -1;15701 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03277 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2505695) 67108864, degreeTerms% "03277 1;03280 -1;09031 -1;13392 -1;10729 -2;14054 -2;11608 -1;14401 -1;14027 -1;15424 -1;14881 -2;15511 -2;15261 -1;15701 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03280 B10752.0;09031 B10752.81;10729 B10752.100;10729 B10752.101;11608 B10752.131;13392 B10752.102;14054 B10752.86;14054 B10752.87;14401 B10752.130;14027 B10752.5;14881 B10752.103;14881 B10752.104;15261 B10752.8;15424 B10752.105;15511 B10752.14;15511 B10752.15;15701 B10752.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03277 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (20831) 33554432, degreeTerms% "03277 1;03278 -1;12086 -1;14030 -1;13191 -2;14884 -2;14540 -1;15262 -1;14027 -1;15424 -1;14881 -2;15511 -2;15261 -1;15701 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03278 B10752.0;12086 B10752.1;13191 B10752.2;13191 B10752.3;14540 B10752.4;14027 B10752.5;14881 B10752.103;14881 B10752.104;15261 B10752.8;14030 B10752.9;14884 B10752.10;14884 B10752.11;15262 B10752.12;15424 B10752.105;15511 B10752.14;15511 B10752.15;15701 B10752.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09028 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-89257) 33554432, degreeTerms% "09028 1;09033 -1;17842 -1;19705 -2;21015 -1;22881 -1;26955 -2;30850 -1;23114 -1;27168 -2;31129 -1;30709 -1;36943 -2;37998 -1;32552 -1;32774 -2;33877 -1;38224 -1;38747 -2;39801 -1;38437 -1;39108 -2;39886 -1;39995 -1;40185 -2;40332 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09033 B10752.17;17842 B10752.18;19705 B10752.19;19705 B10752.20;21015 B10752.21;22881 B10752.22;26955 B10752.23;26955 B10752.24;30850 B10752.25;23114 B10752.26;27168 B10752.27;27168 B10752.28;31129 B10752.29;30709 B10752.30;36943 B10752.31;36943 B10752.32;37998 B10752.33;32552 B10752.34;32774 B10752.35;32774 B10752.36;33877 B10752.37;38224 B10752.38;38747 B10752.107;38747 B10752.108;39801 B10752.109;38437 B10752.42;39108 B10752.43;39108 B10752.44;39886 B10752.45;39995 B10752.46;40185 B10752.47;40185 B10752.48;40332 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09028 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (44255) 67108864, degreeTerms% "09028 1;09032 -1;18567 -1;19705 -1;20385 -1;21015 -1;26481 -1;26955 -1;28957 -1;30850 -1;26818 -1;27168 -1;30960 -1;31129 -1;36842 -1;36943 -1;37952 -1;37998 -1;28709 -1;32774 -1;29942 -1;33877 -1;37127 -1;38747 -1;37511 -1;39801 -1;39017 -1;39108 -1;39849 -1;39886 -1;40080 -1;40185 -1;40256 -1;40332 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09032 B10752.50;18567 B10752.51;19705 B10752.19;20385 B10752.52;21015 B10752.21;26481 B10752.53;26955 B10752.23;28957 B10752.54;30850 B10752.25;26818 B10752.55;27168 B10752.27;30960 B10752.56;31129 B10752.29;36842 B10752.57;36943 B10752.31;37952 B10752.58;37998 B10752.33;28709 B10752.59;32774 B10752.35;29942 B10752.60;33877 B10752.37;37127 B10752.61;38747 B10752.107;37511 B10752.62;39801 B10752.109;39017 B10752.63;39108 B10752.43;39849 B10752.64;39886 B10752.45;40080 B10752.65;40185 B10752.47;40256 B10752.66;40332 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows10896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10912

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09028 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (44255) 67108864, degreeTerms% "09028 1;09032 -1;18567 -1;19705 -1;20385 -1;21015 -1;26481 -1;26955 -1;28957 -1;30850 -1;26818 -1;27168 -1;30960 -1;31129 -1;36842 -1;36943 -1;37952 -1;37998 -1;28709 -1;32774 -1;29942 -1;33877 -1;37127 -1;38747 -1;37511 -1;39801 -1;39017 -1;39108 -1;39849 -1;39886 -1;40080 -1;40185 -1;40256 -1;40332 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09032 B10752.50;18567 B10752.51;19705 B10752.19;20385 B10752.52;21015 B10752.21;26481 B10752.53;26955 B10752.23;28957 B10752.54;30850 B10752.25;26818 B10752.55;27168 B10752.27;30960 B10752.56;31129 B10752.29;36842 B10752.57;36943 B10752.31;37952 B10752.58;37998 B10752.33;28709 B10752.59;32774 B10752.35;29942 B10752.60;33877 B10752.37;37127 B10752.61;38747 B10752.107;37511 B10752.62;39801 B10752.109;39017 B10752.63;39108 B10752.43;39849 B10752.64;39886 B10752.45;40080 B10752.65;40185 B10752.47;40256 B10752.66;40332 B10752.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09028 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-141) 32768, degreeTerms% "09028 1;09031 -1;22518 -1;22881 -1;26481 -2;26955 -2;28957 -1;30850 -1;30365 -1;30709 -1;36842 -2;36943 -2;37952 -1;37998 -1;37009 -1;38224 -1;37127 -2;38747 -2;37511 -1;39801 -1;39934 -1;39995 -1;40080 -2;40185 -2;40256 -1;40332 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09031 B10752.17;22518 B10752.67;22881 B10752.22;26481 B10752.53;26955 B10752.23;26481 B10752.68;26955 B10752.24;28957 B10752.54;30850 B10752.25;30365 B10752.69;30709 B10752.30;36842 B10752.57;36943 B10752.31;36842 B10752.70;36943 B10752.32;37952 B10752.58;37998 B10752.33;37009 B10752.71;38224 B10752.38;37127 B10752.61;38747 B10752.107;37127 B10752.72;38747 B10752.108;37511 B10752.62;39801 B10752.109;39934 B10752.73;39995 B10752.46;40080 B10752.65;40185 B10752.47;40080 B10752.74;40185 B10752.48;40256 B10752.66;40332 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09028 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (69627) 16777216, degreeTerms% "09028 1;09030 -1;22608 -1;23114 -1;26818 -2;27168 -2;30960 -1;31129 -1;30365 -1;30709 -1;36842 -2;36943 -2;37952 -1;37998 -1;38386 -1;38437 -1;39017 -2;39108 -2;39849 -1;39886 -1;39934 -1;39995 -1;40080 -2;40185 -2;40256 -1;40332 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09030 B10752.17;22608 B10752.75;23114 B10752.26;26818 B10752.55;27168 B10752.27;26818 B10752.76;27168 B10752.28;30960 B10752.56;31129 B10752.29;30365 B10752.69;30709 B10752.30;36842 B10752.57;36943 B10752.31;36842 B10752.70;36943 B10752.32;37952 B10752.58;37998 B10752.33;38386 B10752.77;38437 B10752.42;39017 B10752.63;39108 B10752.43;39017 B10752.78;39108 B10752.44;39849 B10752.64;39886 B10752.45;39934 B10752.73;39995 B10752.46;40080 B10752.65;40185 B10752.47;40080 B10752.74;40185 B10752.48;40256 B10752.66;40332 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09028 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-111127) 8388608, degreeTerms% "09028 1;09029 -1;28101 -1;32552 -1;28709 -2;32774 -2;29942 -1;33877 -1;37009 -1;38224 -1;37127 -2;38747 -2;37511 -1;39801 -1;38386 -1;38437 -1;39017 -2;39108 -2;39849 -1;39886 -1;39934 -1;39995 -1;40080 -2;40185 -2;40256 -1;40332 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09029 B10752.17;28101 B10752.79;32552 B10752.34;28709 B10752.59;32774 B10752.35;28709 B10752.80;32774 B10752.36;29942 B10752.60;33877 B10752.37;37009 B10752.71;38224 B10752.38;37127 B10752.61;38747 B10752.107;37127 B10752.72;38747 B10752.108;37511 B10752.62;39801 B10752.109;38386 B10752.77;38437 B10752.42;39017 B10752.63;39108 B10752.43;39017 B10752.78;39108 B10752.44;39849 B10752.64;39886 B10752.45;39934 B10752.73;39995 B10752.46;40080 B10752.65;40185 B10752.47;40080 B10752.74;40185 B10752.48;40256 B10752.66;40332 B10752.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03289 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-66773) 4194304, degreeTerms% "03289 1;03291 -1;09040 -1;10742 -1;10770 -1;11621 -1;13397 -1;14060 -1;14079 -1;14405 -1;14037 -1;14910 -1;14931 -1;15274 -1;15429 -1;15522 -1;15535 -1;15711 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03291 B10752.0;09040 B10752.96;10742 B10752.106;10770 B10752.95;11621 B10752.92;13397 B10752.102;14060 B10752.86;14079 B10752.87;14405 B10752.130;14037 B10752.9;14910 B10752.10;14931 B10752.11;15274 B10752.12;15429 B10752.105;15522 B10752.14;15535 B10752.15;15711 B10752.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03289 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-755323) 67108864, degreeTerms% "03289 1;03303 -1;06820 -1;10742 -1;08143 -1;11621 -1;10735 -1;14060 -1;11613 -1;14405 -1;13197 -1;14910 -1;14543 -1;15274 -1;14888 -1;15522 -1;15265 -1;15711 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03303 B10752.0;06820 B10752.89;08143 B10752.90;10735 B10752.100;11613 B10752.131;10742 B10752.106;11621 B10752.92;14060 B10752.86;14405 B10752.130;13197 B10752.2;14543 B10752.4;14888 B10752.103;15265 B10752.8;14910 B10752.10;15274 B10752.12;15522 B10752.14;15711 B10752.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03289 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-357229) 67108864, degreeTerms% "03289 1;03298 -1;06839 -1;10770 -1;08143 -1;11621 -1;10762 -1;14079 -1;11613 -1;14405 -1;13222 -1;14931 -1;14543 -1;15274 -1;14914 -1;15535 -1;15265 -1;15711 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03298 B10752.0;06839 B10752.94;08143 B10752.90;10762 B10752.101;11613 B10752.131;10770 B10752.95;11621 B10752.92;14079 B10752.87;14405 B10752.130;13222 B10752.3;14543 B10752.4;14914 B10752.104;15265 B10752.8;14931 B10752.11;15274 B10752.12;15535 B10752.15;15711 B10752.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03289 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-73697) 16777216, degreeTerms% "03289 1;03294 -1;08938 -1;13397 -1;10735 -1;14060 -1;10762 -1;14079 -1;11613 -1;14405 -1;13876 -1;15429 -1;14888 -1;15522 -1;14914 -1;15535 -1;15265 -1;15711 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03294 B10752.0;08938 B10752.81;10735 B10752.100;10762 B10752.101;11613 B10752.131;13397 B10752.102;14060 B10752.86;14079 B10752.87;14405 B10752.130;13876 B10752.5;14888 B10752.103;14914 B10752.104;15265 B10752.8;15429 B10752.105;15522 B10752.14;15535 B10752.15;15711 B10752.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03289 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-100887) 16777216, degreeTerms% "03289 1;03290 -1;12091 -1;14037 -1;13197 -1;14910 -1;13222 -1;14931 -1;14543 -1;15274 -1;13876 -1;15429 -1;14888 -1;15522 -1;14914 -1;15535 -1;15265 -1;15711 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03290 B10752.0;12091 B10752.1;13197 B10752.2;13222 B10752.3;14543 B10752.4;13876 B10752.5;14888 B10752.103;14914 B10752.104;15265 B10752.8;14037 B10752.9;14910 B10752.10;14931 B10752.11;15274 B10752.12;15429 B10752.105;15522 B10752.14;15535 B10752.15;15711 B10752.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09034 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-469623) 33554432, degreeTerms% "09034 1;09040 -1;17843 -1;19706 -1;19709 -1;21016 -1;22875 -1;26956 -1;26959 -1;30851 -1;23115 -1;27171 -1;27173 -1;31132 -1;30698 -1;36945 -1;36947 -1;38000 -1;32554 -1;32777 -1;32780 -1;33880 -1;38225 -1;38750 -1;38753 -1;39803 -1;38439 -1;39110 -1;39112 -1;39887 -1;39996 -1;40186 -1;40188 -1;40333 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09040 B10752.17;17843 B10752.18;19706 B10752.19;19709 B10752.20;21016 B10752.21;22875 B10752.22;26956 B10752.23;26959 B10752.24;30851 B10752.25;23115 B10752.26;27171 B10752.27;27173 B10752.28;31132 B10752.29;30698 B10752.30;36945 B10752.31;36947 B10752.32;38000 B10752.33;32554 B10752.34;32777 B10752.35;32780 B10752.36;33880 B10752.37;38225 B10752.38;38750 B10752.107;38753 B10752.108;39803 B10752.109;38439 B10752.42;39110 B10752.43;39112 B10752.44;39887 B10752.132;39996 B10752.46;40186 B10752.47;40188 B10752.48;40333 B10752.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09034 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-141717) 33554432, degreeTerms% "09034 1;09039 -1;18568 -1;19706 -1;20387 -1;21016 -1;26482 -1;26956 -1;28959 -1;30851 -1;26819 -1;27171 -1;30962 -1;31132 -1;36844 -1;36945 -1;37954 -1;38000 -1;28711 -1;32777 -1;29945 -1;33880 -1;37130 -1;38750 -1;37513 -1;39803 -1;39019 -1;39110 -1;39850 -1;39887 -1;40081 -1;40186 -1;40257 -1;40333 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09039 B10752.17;18568 B10752.51;19706 B10752.19;20387 B10752.52;21016 B10752.21;26482 B10752.53;26956 B10752.23;28959 B10752.54;30851 B10752.25;26819 B10752.55;27171 B10752.27;30962 B10752.56;31132 B10752.29;36844 B10752.57;36945 B10752.31;37954 B10752.58;38000 B10752.33;28711 B10752.59;32777 B10752.35;29945 B10752.60;33880 B10752.37;37130 B10752.61;38750 B10752.107;37513 B10752.62;39803 B10752.109;39019 B10752.63;39110 B10752.43;39850 B10752.133;39887 B10752.132;40081 B10752.65;40186 B10752.47;40257 B10752.66;40333 B10752.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09034 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-284745) 33554432, degreeTerms% "09034 1;09038 -1;18574 -1;19709 -1;20387 -1;21016 -1;26485 -1;26959 -1;28959 -1;30851 -1;26823 -1;27173 -1;30962 -1;31132 -1;36846 -1;36947 -1;37954 -1;38000 -1;28715 -1;32780 -1;29945 -1;33880 -1;37133 -1;38753 -1;37513 -1;39803 -1;39021 -1;39112 -1;39850 -1;39887 -1;40083 -1;40188 -1;40257 -1;40333 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09038 B10752.17;18574 B10752.99;19709 B10752.20;20387 B10752.52;21016 B10752.21;26485 B10752.68;26959 B10752.24;28959 B10752.54;30851 B10752.25;26823 B10752.76;27173 B10752.28;30962 B10752.56;31132 B10752.29;36846 B10752.70;36947 B10752.32;37954 B10752.58;38000 B10752.33;28715 B10752.80;32780 B10752.36;29945 B10752.60;33880 B10752.37;37133 B10752.72;38753 B10752.108;37513 B10752.62;39803 B10752.109;39021 B10752.78;39112 B10752.44;39850 B10752.133;39887 B10752.132;40083 B10752.74;40188 B10752.48;40257 B10752.66;40333 B10752.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09034 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-322203) 33554432, degreeTerms% "09034 1;09037 -1;22511 -1;22875 -1;26482 -1;26956 -1;26485 -1;26959 -1;28959 -1;30851 -1;30354 -1;30698 -1;36844 -1;36945 -1;36846 -1;36947 -1;37954 -1;38000 -1;37010 -1;38225 -1;37130 -1;38750 -1;37133 -1;38753 -1;37513 -1;39803 -1;39935 -1;39996 -1;40081 -1;40186 -1;40083 -1;40188 -1;40257 -1;40333 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09037 B10752.17;22511 B10752.128;22875 B10752.22;26482 B10752.53;26956 B10752.23;26485 B10752.68;26959 B10752.24;28959 B10752.54;30851 B10752.25;30354 B10752.69;30698 B10752.30;36844 B10752.57;36945 B10752.31;36846 B10752.70;36947 B10752.32;37954 B10752.58;38000 B10752.33;37010 B10752.129;38225 B10752.38;37130 B10752.61;38750 B10752.107;37133 B10752.72;38753 B10752.108;37513 B10752.62;39803 B10752.109;39935 B10752.73;39996 B10752.46;40081 B10752.65;40186 B10752.47;40083 B10752.74;40188 B10752.48;40257 B10752.66;40333 B10752.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09034 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-536955) 67108864, degreeTerms% "09034 1;09036 -1;22609 -1;23115 -1;26819 -1;27171 -1;26823 -1;27173 -1;30962 -1;31132 -1;30354 -1;30698 -1;36844 -1;36945 -1;36846 -1;36947 -1;37954 -1;38000 -1;38388 -1;38439 -1;39019 -1;39110 -1;39021 -1;39112 -1;39850 -1;39887 -1;39935 -1;39996 -1;40081 -1;40186 -1;40083 -1;40188 -1;40257 -1;40333 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09036 B10752.17;22609 B10752.75;23115 B10752.26;26819 B10752.55;27171 B10752.27;26823 B10752.76;27173 B10752.28;30962 B10752.56;31132 B10752.29;30354 B10752.69;30698 B10752.30;36844 B10752.57;36945 B10752.31;36846 B10752.70;36947 B10752.32;37954 B10752.58;38000 B10752.33;38388 B10752.77;38439 B10752.42;39019 B10752.63;39110 B10752.43;39021 B10752.78;39112 B10752.44;39850 B10752.133;39887 B10752.132;39935 B10752.73;39996 B10752.46;40081 B10752.65;40186 B10752.47;40083 B10752.74;40188 B10752.48;40257 B10752.66;40333 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09034 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-718825) 33554432, degreeTerms% "09034 1;09035 -1;28103 -1;32554 -1;28711 -1;32777 -1;28715 -1;32780 -1;29945 -1;33880 -1;37010 -1;38225 -1;37130 -1;38750 -1;37133 -1;38753 -1;37513 -1;39803 -1;38388 -1;38439 -1;39019 -1;39110 -1;39021 -1;39112 -1;39850 -1;39887 -1;39935 -1;39996 -1;40081 -1;40186 -1;40083 -1;40188 -1;40257 -1;40333 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09035 B10752.17;28103 B10752.79;32554 B10752.34;28711 B10752.59;32777 B10752.35;28715 B10752.80;32780 B10752.36;29945 B10752.60;33880 B10752.37;37010 B10752.129;38225 B10752.38;37130 B10752.61;38750 B10752.107;37133 B10752.72;38753 B10752.108;37513 B10752.62;39803 B10752.109;38388 B10752.77;38439 B10752.42;39019 B10752.63;39110 B10752.43;39021 B10752.78;39112 B10752.44;39850 B10752.133;39887 B10752.132;39935 B10752.73;39996 B10752.46;40081 B10752.65;40186 B10752.47;40083 B10752.74;40188 B10752.48;40257 B10752.66;40333 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03310 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-690295) 33554432, degreeTerms% "03310 1;03312 -1;09047 -1;10756 -1;10777 -1;11627 -1;13404 -1;14073 -1;14086 -1;14411 -1;13991 -1;14903 -1;14924 -1;15275 -1;15436 -1;15529 -1;15542 -1;15718 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03312 B10752.0;09047 B10752.96;10756 B10752.106;10777 B10752.95;11627 B10752.92;13404 B10752.102;14073 B10752.86;14086 B10752.87;14411 B10752.130;13991 B10752.9;14903 B10752.10;14924 B10752.11;15275 B10752.110;15436 B10752.105;15529 B10752.14;15542 B10752.15;15718 B10752.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows10912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10928

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03310 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-19761) 4194304, degreeTerms% "03310 1;03320 -1;06827 -1;10756 -1;08150 -1;11627 -1;10755 -1;14073 -1;11626 -1;14411 -1;13147 -1;14903 -1;14544 -1;15275 -1;14900 -1;15529 -1;15272 -1;15718 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03320 B10752.0;06827 B10752.89;08150 B10752.90;10755 B10752.100;11626 B10752.131;10756 B10752.106;11627 B10752.92;14073 B10752.86;14411 B10752.130;13147 B10752.2;14544 B10752.111;14900 B10752.103;15272 B10752.8;14903 B10752.10;15275 B10752.110;15529 B10752.14;15718 B10752.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03310 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (84593) 8388608, degreeTerms% "03310 1;03316 -1;06846 -1;10777 -1;08150 -1;11627 -1;10776 -1;14086 -1;11626 -1;14411 -1;13210 -1;14924 -1;14544 -1;15275 -1;14921 -1;15542 -1;15272 -1;15718 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03316 B10752.0;06846 B10752.94;08150 B10752.90;10776 B10752.101;11626 B10752.131;10777 B10752.95;11627 B10752.92;14086 B10752.87;14411 B10752.130;13210 B10752.3;14544 B10752.111;14921 B10752.104;15272 B10752.8;14924 B10752.11;15275 B10752.110;15542 B10752.15;15718 B10752.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03310 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4282155) 67108864, degreeTerms% "03310 1;03313 -1;09044 -1;13404 -1;10755 -1;14073 -1;10776 -1;14086 -1;11626 -1;14411 -1;13987 -1;15436 -1;14900 -1;15529 -1;14921 -1;15542 -1;15272 -1;15718 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03313 B10752.0;09044 B10752.81;10755 B10752.100;10776 B10752.101;11626 B10752.131;13404 B10752.102;14073 B10752.86;14086 B10752.87;14411 B10752.130;13987 B10752.5;14900 B10752.103;14921 B10752.104;15272 B10752.8;15436 B10752.105;15529 B10752.14;15542 B10752.15;15718 B10752.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03310 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (73709) 16777216, degreeTerms% "03310 1;03311 -1;12038 -1;13991 -1;13147 -1;14903 -1;13210 -1;14924 -1;14544 -1;15275 -1;13987 -1;15436 -1;14900 -1;15529 -1;14921 -1;15542 -1;15272 -1;15718 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03311 B10752.0;12038 B10752.1;13147 B10752.2;13210 B10752.3;14544 B10752.111;13987 B10752.5;14900 B10752.103;14921 B10752.104;15272 B10752.8;13991 B10752.9;14903 B10752.10;14924 B10752.11;15275 B10752.110;15436 B10752.105;15529 B10752.14;15542 B10752.15;15718 B10752.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09041 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-681509) 67108864, degreeTerms% "09041 1;09047 -1;17844 -1;19707 -1;19710 -1;21017 -1;22882 -1;26958 -1;26960 -1;30852 -1;23108 -1;27169 -1;27172 -1;31131 -1;30706 -1;36946 -1;36948 -1;38001 -1;32555 -1;32778 -1;32781 -1;33881 -1;38226 -1;38751 -1;38754 -1;39804 -1;38438 -1;39109 -1;39111 -1;39887 -1;39997 -1;40187 -1;40189 -1;40334 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09047 B10752.17;17844 B10752.18;19707 B10752.19;19710 B10752.20;21017 B10752.21;22882 B10752.22;26958 B10752.23;26960 B10752.24;30852 B10752.25;23108 B10752.26;27169 B10752.27;27172 B10752.28;31131 B10752.29;30706 B10752.30;36946 B10752.31;36948 B10752.32;38001 B10752.33;32555 B10752.34;32778 B10752.35;32781 B10752.36;33881 B10752.37;38226 B10752.38;38751 B10752.107;38754 B10752.108;39804 B10752.109;38438 B10752.42;39109 B10752.43;39111 B10752.44;39887 B10752.45;39997 B10752.46;40187 B10752.47;40189 B10752.48;40334 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09041 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-49221) 67108864, degreeTerms% "09041 1;09046 -1;18569 -1;19707 -1;20388 -1;21017 -1;26484 -1;26958 -1;28961 -1;30852 -1;26812 -1;27169 -1;30961 -1;31131 -1;36845 -1;36946 -1;37955 -1;38001 -1;28713 -1;32778 -1;29946 -1;33881 -1;37131 -1;38751 -1;37514 -1;39804 -1;39018 -1;39109 -1;39850 -1;39887 -1;40082 -1;40187 -1;40258 -1;40334 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09046 B10752.17;18569 B10752.51;19707 B10752.19;20388 B10752.52;21017 B10752.21;26484 B10752.53;26958 B10752.23;28961 B10752.54;30852 B10752.25;26812 B10752.55;27169 B10752.27;30961 B10752.56;31131 B10752.29;36845 B10752.57;36946 B10752.31;37955 B10752.58;38001 B10752.33;28713 B10752.59;32778 B10752.35;29946 B10752.60;33881 B10752.37;37131 B10752.61;38751 B10752.107;37514 B10752.62;39804 B10752.109;39018 B10752.63;39109 B10752.43;39850 B10752.64;39887 B10752.45;40082 B10752.65;40187 B10752.47;40258 B10752.66;40334 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09041 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2877) 67108864, degreeTerms% "09041 1;09045 -1;18575 -1;19710 -1;20388 -1;21017 -1;26486 -1;26960 -1;28961 -1;30852 -1;26821 -1;27172 -1;30961 -1;31131 -1;36847 -1;36948 -1;37955 -1;38001 -1;28716 -1;32781 -1;29946 -1;33881 -1;37134 -1;38754 -1;37514 -1;39804 -1;39020 -1;39111 -1;39850 -1;39887 -1;40084 -1;40189 -1;40258 -1;40334 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09045 B10752.17;18575 B10752.99;19710 B10752.20;20388 B10752.52;21017 B10752.21;26486 B10752.68;26960 B10752.24;28961 B10752.54;30852 B10752.25;26821 B10752.76;27172 B10752.28;30961 B10752.56;31131 B10752.29;36847 B10752.70;36948 B10752.32;37955 B10752.58;38001 B10752.33;28716 B10752.80;32781 B10752.36;29946 B10752.60;33881 B10752.37;37134 B10752.72;38754 B10752.108;37514 B10752.62;39804 B10752.109;39020 B10752.78;39111 B10752.44;39850 B10752.64;39887 B10752.45;40084 B10752.74;40189 B10752.48;40258 B10752.66;40334 B10752.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09041 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-453143) 67108864, degreeTerms% "09041 1;09044 -1;22519 -1;22882 -1;26484 -1;26958 -1;26486 -1;26960 -1;28961 -1;30852 -1;30362 -1;30706 -1;36845 -1;36946 -1;36847 -1;36948 -1;37955 -1;38001 -1;37011 -1;38226 -1;37131 -1;38751 -1;37134 -1;38754 -1;37514 -1;39804 -1;39936 -1;39997 -1;40082 -1;40187 -1;40084 -1;40189 -1;40258 -1;40334 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09044 B10752.17;22519 B10752.67;22882 B10752.22;26484 B10752.53;26958 B10752.23;26486 B10752.68;26960 B10752.24;28961 B10752.54;30852 B10752.25;30362 B10752.69;30706 B10752.30;36845 B10752.57;36946 B10752.31;36847 B10752.70;36948 B10752.32;37955 B10752.58;38001 B10752.33;37011 B10752.71;38226 B10752.38;37131 B10752.61;38751 B10752.107;37134 B10752.72;38754 B10752.108;37514 B10752.62;39804 B10752.109;39936 B10752.73;39997 B10752.46;40082 B10752.65;40187 B10752.47;40084 B10752.74;40189 B10752.48;40258 B10752.66;40334 B10752.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09041 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (84615) 67108864, degreeTerms% "09041 1;09043 -1;22602 -1;23108 -1;26812 -1;27169 -1;26821 -1;27172 -1;30961 -1;31131 -1;30362 -1;30706 -1;36845 -1;36946 -1;36847 -1;36948 -1;37955 -1;38001 -1;38387 -1;38438 -1;39018 -1;39109 -1;39020 -1;39111 -1;39850 -1;39887 -1;39936 -1;39997 -1;40082 -1;40187 -1;40084 -1;40189 -1;40258 -1;40334 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09043 B10752.17;22602 B10752.75;23108 B10752.26;26812 B10752.55;27169 B10752.27;26821 B10752.76;27172 B10752.28;30961 B10752.56;31131 B10752.29;30362 B10752.69;30706 B10752.30;36845 B10752.57;36946 B10752.31;36847 B10752.70;36948 B10752.32;37955 B10752.58;38001 B10752.33;38387 B10752.77;38438 B10752.42;39018 B10752.63;39109 B10752.43;39020 B10752.78;39111 B10752.44;39850 B10752.64;39887 B10752.45;39936 B10752.73;39997 B10752.46;40082 B10752.65;40187 B10752.47;40084 B10752.74;40189 B10752.48;40258 B10752.66;40334 B10752.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09041 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1299933) 67108864, degreeTerms% "09041 1;09042 -1;28104 -1;32555 -1;28713 -1;32778 -1;28716 -1;32781 -1;29946 -1;33881 -1;37011 -1;38226 -1;37131 -1;38751 -1;37134 -1;38754 -1;37514 -1;39804 -1;38387 -1;38438 -1;39018 -1;39109 -1;39020 -1;39111 -1;39850 -1;39887 -1;39936 -1;39997 -1;40082 -1;40187 -1;40084 -1;40189 -1;40258 -1;40334 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09042 B10752.17;28104 B10752.79;32555 B10752.34;28713 B10752.59;32778 B10752.35;28716 B10752.80;32781 B10752.36;29946 B10752.60;33881 B10752.37;37011 B10752.71;38226 B10752.38;37131 B10752.61;38751 B10752.107;37134 B10752.72;38754 B10752.108;37514 B10752.62;39804 B10752.109;38387 B10752.77;38438 B10752.42;39018 B10752.63;39109 B10752.43;39020 B10752.78;39111 B10752.44;39850 B10752.64;39887 B10752.45;39936 B10752.73;39997 B10752.46;40082 B10752.65;40187 B10752.47;40084 B10752.74;40189 B10752.48;40258 B10752.66;40334 B10752.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03338 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-52727) 8388608, degreeTerms% "03338 1;03340 -1;09054 -1;10797 -1;10895 -1;11684 -1;13418 -1;14105 -1;14244 -1;14421 -1;14044 -1;15019 -1;15106 -1;15362 -1;15456 -1;15567 -1;15634 -1;15740 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03340 B10752.0;09054 B10752.96;10797 B10752.106;10895 B10752.95;11684 B10752.92;13418 B10752.102;14105 B10752.86;14244 B10752.87;14421 B10752.130;14044 B10752.9;15019 B10752.10;15106 B10752.11;15362 B10752.12;15456 B10752.105;15567 B10752.14;15634 B10752.15;15740 B10752.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03338 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-361709) 33554432, degreeTerms% "03338 1;03352 -1;06858 -1;10797 -1;08159 -1;11684 -1;10729 -1;14105 -1;11638 -1;14421 -1;13235 -1;15019 -1;14553 -1;15362 -1;14881 -1;15567 -1;15289 -1;15740 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03352 B10752.0;06858 B10752.89;08159 B10752.90;10729 B10752.82;11638 B10752.131;10797 B10752.106;11684 B10752.92;14105 B10752.86;14421 B10752.130;13235 B10752.2;14553 B10752.4;14881 B10752.6;15289 B10752.8;15019 B10752.10;15362 B10752.12;15567 B10752.14;15740 B10752.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03338 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-584257) 67108864, degreeTerms% "03338 1;03347 -1;06969 -1;10895 -1;08159 -1;11684 -1;10874 -1;14244 -1;11638 -1;14421 -1;13365 -1;15106 -1;14553 -1;15362 -1;15046 -1;15634 -1;15289 -1;15740 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03347 B10752.0;06969 B10752.94;08159 B10752.90;10874 B10752.101;11638 B10752.131;10895 B10752.95;11684 B10752.92;14244 B10752.87;14421 B10752.130;13365 B10752.3;14553 B10752.4;15046 B10752.104;15289 B10752.8;15106 B10752.11;15362 B10752.12;15634 B10752.15;15740 B10752.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03338 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-461647) 67108864, degreeTerms% "03338 1;03343 -1;08911 -1;13418 -1;10729 -1;14105 -1;10874 -1;14244 -1;11638 -1;14421 -1;13828 -1;15456 -1;14881 -1;15567 -1;15046 -1;15634 -1;15289 -1;15740 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03343 B10752.0;08911 B10752.81;10729 B10752.82;10874 B10752.101;11638 B10752.131;13418 B10752.102;14105 B10752.86;14244 B10752.87;14421 B10752.130;13828 B10752.5;14881 B10752.6;15046 B10752.104;15289 B10752.8;15456 B10752.105;15567 B10752.14;15634 B10752.15;15740 B10752.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03338 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-570173) 67108864, degreeTerms% "03338 1;03339 -1;12103 -1;14044 -1;13235 -1;15019 -1;13365 -1;15106 -1;14553 -1;15362 -1;13828 -1;15456 -1;14881 -1;15567 -1;15046 -1;15634 -1;15289 -1;15740 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03339 B10752.0;12103 B10752.1;13235 B10752.2;13365 B10752.3;14553 B10752.4;13828 B10752.5;14881 B10752.6;15046 B10752.104;15289 B10752.8;14044 B10752.9;15019 B10752.10;15106 B10752.11;15362 B10752.12;15456 B10752.105;15567 B10752.14;15634 B10752.15;15740 B10752.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-591737) 67108864, degreeTerms% "09048 1;09054 -1;17845 -1;19711 -1;19723 -1;21018 -1;22872 -1;26962 -1;26977 -1;30854 -1;23116 -1;27186 -1;27193 -1;31146 -1;30692 -1;36951 -1;36958 -1;38004 -1;32568 -1;32807 -1;32831 -1;33908 -1;38227 -1;38776 -1;38790 -1;39815 -1;38444 -1;39117 -1;39122 -1;39888 -1;39998 -1;40190 -1;40197 -1;40335 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09054 B10752.17;17845 B10752.18;19711 B10752.19;19723 B10752.20;21018 B10752.21;22872 B10752.22;26962 B10752.23;26977 B10752.24;30854 B10752.25;23116 B10752.26;27186 B10752.27;27193 B10752.28;31146 B10752.29;30692 B10752.30;36951 B10752.31;36958 B10752.32;38004 B10752.33;32568 B10752.34;32807 B10752.35;32831 B10752.36;33908 B10752.37;38227 B10752.38;38776 B10752.107;38790 B10752.108;39815 B10752.109;38444 B10752.42;39117 B10752.43;39122 B10752.44;39888 B10752.132;39998 B10752.46;40190 B10752.47;40197 B10752.48;40335 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10928
end
