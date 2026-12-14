module

meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10176
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063

@[expose] public section

/- ENReplay.Batches.Degree.B0160 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10240

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (17781) 262144, degreeTerms% "08589 1;08595 -1;17776 -1;19525 -1;19528 -1;20941 -1;22695 -1;26741 -1;26743 -1;30759 -1;22899 -1;26994 -1;26996 -1;30993 -1;30435 -1;36792 -1;36795 -1;37896 -1;32047 -1;32186 -1;32197 -1;33148 -1;38145 -1;38175 -1;38181 -1;38223 -1;38248 -1;38335 -1;38337 -1;38436 -1;38484 -1;38592 -1;38594 -1;38712 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08595 B10176.17;17776 B10176.18;19525 B10176.19;19528 B10176.20;20941 B10176.21;22695 B10176.22;26741 B10176.23;26743 B10176.24;30759 B10176.25;22899 B10176.26;26994 B10176.27;26996 B10176.109;30993 B10176.29;30435 B10176.30;36792 B10176.31;36795 B10176.32;37896 B10176.33;32047 B10176.34;32186 B10176.35;32197 B10176.36;33148 B10176.37;38145 B10176.97;38175 B10176.98;38181 B10176.40;38223 B10176.41;38248 B10176.42;38335 B10176.43;38337 B10176.44;38436 B10176.45;38484 B10176.46;38592 B10176.47;38594 B10176.48;38712 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (335519) 33554432, degreeTerms% "08589 1;08594 -1;18137 -1;19525 -1;20029 -1;20941 -1;24733 -1;26741 -1;28127 -1;30759 -1;26507 -1;26994 -1;30873 -1;30993 -1;34740 -1;36792 -1;37860 -1;37896 -1;27529 -1;32186 -1;29693 -1;33148 -1;32252 -1;38175 -1;37029 -1;38223 -1;38281 -1;38335 -1;38385 -1;38436 -1;38526 -1;38592 -1;38651 -1;38712 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08594 B10176.17;18137 B10176.51;19525 B10176.19;20029 B10176.52;20941 B10176.21;24733 B10176.53;26741 B10176.23;28127 B10176.54;30759 B10176.25;26507 B10176.55;26994 B10176.27;30873 B10176.56;30993 B10176.29;34740 B10176.57;36792 B10176.31;37860 B10176.58;37896 B10176.33;27529 B10176.59;32186 B10176.35;29693 B10176.60;33148 B10176.37;32252 B10176.61;38175 B10176.98;37029 B10176.62;38223 B10176.41;38281 B10176.63;38335 B10176.43;38385 B10176.64;38436 B10176.45;38526 B10176.65;38592 B10176.47;38651 B10176.66;38712 B10176.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (4751153) 33554432, degreeTerms% "08589 1;08593 -1;18151 -1;19528 -1;20029 -1;20941 -1;24754 -1;26743 -1;28127 -1;30759 -1;26511 -1;26996 -1;30873 -1;30993 -1;34748 -1;36795 -1;37860 -1;37896 -1;27543 -1;32197 -1;29693 -1;33148 -1;32254 -1;38181 -1;37029 -1;38223 -1;38282 -1;38337 -1;38385 -1;38436 -1;38527 -1;38594 -1;38651 -1;38712 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08593 B10176.17;18151 B10176.105;19528 B10176.20;20029 B10176.52;20941 B10176.21;24754 B10176.68;26743 B10176.24;28127 B10176.54;30759 B10176.25;26511 B10176.76;26996 B10176.109;30873 B10176.56;30993 B10176.29;34748 B10176.70;36795 B10176.32;37860 B10176.58;37896 B10176.33;27543 B10176.80;32197 B10176.36;29693 B10176.60;33148 B10176.37;32254 B10176.72;38181 B10176.40;37029 B10176.62;38223 B10176.41;38282 B10176.113;38337 B10176.44;38385 B10176.64;38436 B10176.45;38527 B10176.112;38594 B10176.48;38651 B10176.66;38712 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-6046549) 67108864, degreeTerms% "08589 1;08592 -1;21662 -1;22695 -1;24733 -1;26741 -1;24754 -1;26743 -1;28127 -1;30759 -1;25078 -1;30435 -1;34740 -1;36792 -1;34748 -1;36795 -1;37860 -1;37896 -1;23542 -1;38145 -1;32252 -1;38175 -1;32254 -1;38181 -1;37029 -1;38223 -1;32360 -1;38484 -1;38526 -1;38592 -1;38527 -1;38594 -1;38651 -1;38712 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08592 B10176.17;21662 B10176.67;22695 B10176.22;24733 B10176.53;26741 B10176.23;24754 B10176.68;26743 B10176.24;28127 B10176.54;30759 B10176.25;25078 B10176.69;30435 B10176.30;34740 B10176.57;36792 B10176.31;34748 B10176.70;36795 B10176.32;37860 B10176.58;37896 B10176.33;23542 B10176.71;38145 B10176.97;32252 B10176.61;38175 B10176.98;32254 B10176.72;38181 B10176.40;37029 B10176.62;38223 B10176.41;32360 B10176.73;38484 B10176.46;38526 B10176.65;38592 B10176.47;38527 B10176.112;38594 B10176.48;38651 B10176.66;38712 B10176.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1071117) 67108864, degreeTerms% "08589 1;08591 -1;21907 -1;22899 -1;26507 -1;26994 -1;26511 -1;26996 -1;30873 -1;30993 -1;25078 -1;30435 -1;34740 -1;36792 -1;34748 -1;36795 -1;37860 -1;37896 -1;31294 -1;38248 -1;38281 -1;38335 -1;38282 -1;38337 -1;38385 -1;38436 -1;32360 -1;38484 -1;38526 -1;38592 -1;38527 -1;38594 -1;38651 -1;38712 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08591 B10176.17;21907 B10176.75;22899 B10176.26;26507 B10176.55;26994 B10176.27;26511 B10176.76;26996 B10176.109;30873 B10176.56;30993 B10176.29;25078 B10176.69;30435 B10176.30;34740 B10176.57;36792 B10176.31;34748 B10176.70;36795 B10176.32;37860 B10176.58;37896 B10176.33;31294 B10176.81;38248 B10176.42;38281 B10176.63;38335 B10176.43;38282 B10176.113;38337 B10176.44;38385 B10176.64;38436 B10176.45;32360 B10176.73;38484 B10176.46;38526 B10176.65;38592 B10176.47;38527 B10176.112;38594 B10176.48;38651 B10176.66;38712 B10176.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08589 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (430703) 4194304, degreeTerms% "08589 1;08590 -1;22659 -1;32047 -1;27529 -1;32186 -1;27543 -1;32197 -1;29693 -1;33148 -1;23542 -1;38145 -1;32252 -1;38175 -1;32254 -1;38181 -1;37029 -1;38223 -1;31294 -1;38248 -1;38281 -1;38335 -1;38282 -1;38337 -1;38385 -1;38436 -1;32360 -1;38484 -1;38526 -1;38592 -1;38527 -1;38594 -1;38651 -1;38712 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08590 B10176.17;22659 B10176.79;32047 B10176.34;27529 B10176.59;32186 B10176.35;27543 B10176.80;32197 B10176.36;29693 B10176.60;33148 B10176.37;23542 B10176.71;38145 B10176.97;32252 B10176.61;38175 B10176.98;32254 B10176.72;38181 B10176.40;37029 B10176.62;38223 B10176.41;31294 B10176.81;38248 B10176.42;38281 B10176.63;38335 B10176.43;38282 B10176.113;38337 B10176.44;38385 B10176.64;38436 B10176.45;32360 B10176.73;38484 B10176.46;38526 B10176.65;38592 B10176.47;38527 B10176.112;38594 B10176.48;38651 B10176.66;38712 B10176.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00525 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-408345) 67108864, degreeTerms% "00525 1;00531 -1;01449 -1;01752 -1;02791 -1;03277 -1;02786 -1;03275 -1;03521 -1;03642 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00531 B10176.116;01449 B10176.117;01752 B10176.118;02786 B10176.119;03275 B10176.120;02791 B10176.121;03277 B10176.122;03521 B10176.123;03642 B10176.124"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-408345) 67108864, degreeTerms% "00525 1;00531 -1;01449 -1;01752 -1;02791 -1;03277 -1;02786 -1;03275 -1;03521 -1;03642 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00525 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1770581) 67108864, degreeTerms% "00525 1;00526 -1;02213 -1;02791 -2;03277 -1;03269 -1;03521 -2;03642 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00526 B10176.125;02213 B10176.126;02791 B10176.121;02791 B10176.127;03277 B10176.122;03269 B10176.128;03521 B10176.123;03521 B10176.129;03642 B10176.124"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00525 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-171661) 67108864, degreeTerms% "00525 1;00528 -1;02205 -1;02786 -2;03275 -1;03269 -1;03521 -2;03642 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00528 B10176.125;02205 B10176.130;02786 B10176.119;02786 B10176.131;03275 B10176.120;03269 B10176.128;03521 B10176.123;03521 B10176.129;03642 B10176.124"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02203 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-861087) 67108864, degreeTerms% "02203 1;02204 -1;08601 -1;09803 -2;10974 -1;12424 -1;12588 -2;13391 -1;12827 -1;13600 -2;14026 -1;13025 -1;13803 -2;14302 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02204 B10176.0;08601 B10176.82;12424 B10176.132;09803 B10176.84;12588 B10176.85;09803 B10176.86;12588 B10176.87;10974 B10176.88;13391 B10176.89;12827 B10176.9;13025 B10176.10;13600 B10176.133;13803 B10176.134;13600 B10176.135;13803 B10176.136;14026 B10176.15;14302 B10176.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02203 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-63607) 8388608, degreeTerms% "02203 1;02209 -1;05264 -1;09803 -1;07476 -1;10974 -1;06586 -1;12588 -1;09029 -1;13391 -1;08839 -1;13600 -1;12085 -1;14026 -1;09319 -1;13803 -1;12199 -1;14302 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02209 B10176.90;05264 B10176.91;06586 B10176.92;07476 B10176.93;09029 B10176.94;08839 B10176.3;09319 B10176.4;12085 B10176.7;12199 B10176.8;09803 B10176.84;12588 B10176.85;10974 B10176.88;13391 B10176.89;13600 B10176.133;13803 B10176.134;14026 B10176.15;14302 B10176.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-63607) 8388608, degreeTerms% "02203 1;02209 -1;05264 -1;09803 -1;07476 -1;10974 -1;06586 -1;12588 -1;09029 -1;13391 -1;08839 -1;13600 -1;12085 -1;14026 -1;09319 -1;13803 -1;12199 -1;14302 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02203 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (373169) 67108864, degreeTerms% "02203 1;02214 -1;04621 -1;12424 -1;06586 -2;12588 -2;09029 -1;13391 -1;06806 -1;13025 -1;09319 -2;13803 -2;12199 -1;14302 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02214 B10176.0;04621 B10176.137;06586 B10176.92;06586 B10176.96;09029 B10176.94;06806 B10176.2;09319 B10176.4;09319 B10176.6;12199 B10176.8;12424 B10176.132;12588 B10176.85;12588 B10176.87;13391 B10176.89;13025 B10176.10;13803 B10176.134;13803 B10176.136;14302 B10176.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02203 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-32773) 67108864, degreeTerms% "02203 1;02206 -1;05881 -1;12827 -1;08839 -2;13600 -2;12085 -1;14026 -1;06806 -1;13025 -1;09319 -2;13803 -2;12199 -1;14302 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02206 B10176.0;05881 B10176.1;06806 B10176.2;08839 B10176.3;09319 B10176.4;08839 B10176.5;09319 B10176.6;12085 B10176.7;12199 B10176.8;12827 B10176.9;13025 B10176.10;13600 B10176.133;13803 B10176.134;13600 B10176.135;13803 B10176.136;14026 B10176.15;14302 B10176.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08596 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-548431) 67108864, degreeTerms% "08596 1;08601 -1;17777 -1;19529 -2;20942 -1;22705 -1;26745 -2;30761 -1;22912 -1;26998 -2;30996 -1;30455 -1;36804 -2;37915 -1;32032 -1;32155 -2;33119 -1;38131 -1;38146 -2;38224 -1;38250 -1;38338 -2;38437 -1;38485 -1;38595 -2;38713 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08601 B10176.17;17777 B10176.18;19529 B10176.19;19529 B10176.20;20942 B10176.21;22705 B10176.22;26745 B10176.23;26745 B10176.24;30761 B10176.25;22912 B10176.26;26998 B10176.108;26998 B10176.109;30996 B10176.29;30455 B10176.30;36804 B10176.114;36804 B10176.115;37915 B10176.33;32032 B10176.34;32155 B10176.35;32155 B10176.36;33119 B10176.37;38131 B10176.97;38146 B10176.98;38146 B10176.99;38224 B10176.41;38250 B10176.42;38338 B10176.43;38338 B10176.44;38437 B10176.45;38485 B10176.46;38595 B10176.47;38595 B10176.48;38713 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows10240
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10256

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08596 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-66397) 8388608, degreeTerms% "08596 1;08600 -1;18119 -1;19529 -1;20013 -1;20942 -1;24720 -1;26745 -1;28101 -1;30761 -1;26521 -1;26998 -1;30876 -1;30996 -1;34741 -1;36804 -1;37861 -1;37915 -1;27510 -1;32155 -1;29677 -1;33119 -1;32255 -1;38146 -1;37009 -1;38224 -1;38283 -1;38338 -1;38386 -1;38437 -1;38528 -1;38595 -1;38652 -1;38713 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08600 B10176.50;18119 B10176.51;19529 B10176.19;20013 B10176.52;20942 B10176.21;24720 B10176.53;26745 B10176.23;28101 B10176.54;30761 B10176.25;26521 B10176.55;26998 B10176.108;30876 B10176.56;30996 B10176.29;34741 B10176.57;36804 B10176.114;37861 B10176.58;37915 B10176.33;27510 B10176.59;32155 B10176.35;29677 B10176.60;33119 B10176.37;32255 B10176.61;38146 B10176.98;37009 B10176.62;38224 B10176.41;38283 B10176.110;38338 B10176.43;38386 B10176.64;38437 B10176.45;38528 B10176.111;38595 B10176.47;38652 B10176.66;38713 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-66397) 8388608, degreeTerms% "08596 1;08600 -1;18119 -1;19529 -1;20013 -1;20942 -1;24720 -1;26745 -1;28101 -1;30761 -1;26521 -1;26998 -1;30876 -1;30996 -1;34741 -1;36804 -1;37861 -1;37915 -1;27510 -1;32155 -1;29677 -1;33119 -1;32255 -1;38146 -1;37009 -1;38224 -1;38283 -1;38338 -1;38386 -1;38437 -1;38528 -1;38595 -1;38652 -1;38713 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08596 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-232659) 33554432, degreeTerms% "08596 1;08599 -1;21663 -1;22705 -1;24720 -2;26745 -2;28101 -1;30761 -1;25085 -1;30455 -1;34741 -2;36804 -2;37861 -1;37915 -1;23543 -1;38131 -1;32255 -2;38146 -2;37009 -1;38224 -1;32369 -1;38485 -1;38528 -2;38595 -2;38652 -1;38713 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08599 B10176.17;21663 B10176.67;22705 B10176.22;24720 B10176.53;26745 B10176.23;24720 B10176.68;26745 B10176.24;28101 B10176.54;30761 B10176.25;25085 B10176.69;30455 B10176.30;34741 B10176.57;36804 B10176.114;34741 B10176.70;36804 B10176.115;37861 B10176.58;37915 B10176.33;23543 B10176.71;38131 B10176.97;32255 B10176.61;38146 B10176.98;32255 B10176.72;38146 B10176.99;37009 B10176.62;38224 B10176.41;32369 B10176.73;38485 B10176.46;38528 B10176.111;38595 B10176.47;38528 B10176.112;38595 B10176.48;38652 B10176.66;38713 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08596 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-20787) 2097152, degreeTerms% "08596 1;08598 -1;21926 -1;22912 -1;26521 -2;26998 -2;30876 -1;30996 -1;25085 -1;30455 -1;34741 -2;36804 -2;37861 -1;37915 -1;31309 -1;38250 -1;38283 -2;38338 -2;38386 -1;38437 -1;32369 -1;38485 -1;38528 -2;38595 -2;38652 -1;38713 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08598 B10176.17;21926 B10176.75;22912 B10176.26;26521 B10176.55;26998 B10176.108;26521 B10176.76;26998 B10176.109;30876 B10176.56;30996 B10176.29;25085 B10176.69;30455 B10176.30;34741 B10176.57;36804 B10176.114;34741 B10176.70;36804 B10176.115;37861 B10176.58;37915 B10176.33;31309 B10176.77;38250 B10176.42;38283 B10176.110;38338 B10176.43;38283 B10176.113;38338 B10176.44;38386 B10176.64;38437 B10176.45;32369 B10176.73;38485 B10176.46;38528 B10176.111;38595 B10176.47;38528 B10176.112;38595 B10176.48;38652 B10176.66;38713 B10176.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08596 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-702687) 67108864, degreeTerms% "08596 1;08597 -1;22674 -1;32032 -1;27510 -2;32155 -2;29677 -1;33119 -1;23543 -1;38131 -1;32255 -2;38146 -2;37009 -1;38224 -1;31309 -1;38250 -1;38283 -2;38338 -2;38386 -1;38437 -1;32369 -1;38485 -1;38528 -2;38595 -2;38652 -1;38713 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08597 B10176.17;22674 B10176.79;32032 B10176.34;27510 B10176.59;32155 B10176.35;27510 B10176.80;32155 B10176.36;29677 B10176.60;33119 B10176.37;23543 B10176.71;38131 B10176.97;32255 B10176.61;38146 B10176.98;32255 B10176.72;38146 B10176.99;37009 B10176.62;38224 B10176.41;31309 B10176.77;38250 B10176.42;38283 B10176.110;38338 B10176.43;38283 B10176.113;38338 B10176.44;38386 B10176.64;38437 B10176.45;32369 B10176.73;38485 B10176.46;38528 B10176.111;38595 B10176.47;38528 B10176.112;38595 B10176.48;38652 B10176.66;38713 B10176.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-560783) 33554432, degreeTerms% "00544 1;00563 -1;01468 -1;01763 -1;02810 -1;03292 -1;02841 -1;03308 -1;03551 -1;03668 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00563 B10176.125;01468 B10176.117;01763 B10176.138;02810 B10176.119;03292 B10176.120;02841 B10176.121;03308 B10176.139;03551 B10176.123;03668 B10176.124"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1764791) 67108864, degreeTerms% "00544 1;00553 -1;01505 -1;01763 -1;02867 -1;03292 -1;02883 -1;03308 -1;03564 -1;03668 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00553 B10176.125;01505 B10176.140;01763 B10176.138;02867 B10176.131;03292 B10176.120;02883 B10176.127;03308 B10176.139;03564 B10176.129;03668 B10176.124"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-223351) 67108864, degreeTerms% "00544 1;00547 -1;02101 -1;02810 -1;02867 -1;03292 -1;03212 -1;03551 -1;03564 -1;03668 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00547 B10176.125;02101 B10176.130;02810 B10176.119;02867 B10176.131;03292 B10176.120;03212 B10176.128;03551 B10176.123;03564 B10176.129;03668 B10176.124"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00544 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-955281) 16777216, degreeTerms% "00544 1;00545 -1;02221 -1;02841 -1;02883 -1;03308 -1;03212 -1;03551 -1;03564 -1;03668 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00545 B10176.125;02221 B10176.126;02841 B10176.121;02883 B10176.127;03308 B10176.139;03212 B10176.128;03551 B10176.123;03564 B10176.129;03668 B10176.124"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02087 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1603427) 67108864, degreeTerms% "02087 1;02088 -1;08608 -1;09810 -1;09831 -1;10980 -1;12390 -1;12595 -1;12616 -1;13396 -1;12790 -1;13506 -1;13553 -1;13986 -1;12923 -1;13709 -1;13756 -1;14262 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02088 B10176.0;08608 B10176.82;12390 B10176.132;09810 B10176.84;12595 B10176.85;09831 B10176.86;12616 B10176.87;10980 B10176.88;13396 B10176.89;12790 B10176.9;12923 B10176.10;13506 B10176.11;13709 B10176.12;13553 B10176.13;13756 B10176.14;13986 B10176.15;14262 B10176.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02087 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-871993) 67108864, degreeTerms% "02087 1;02097 -1;05222 -1;09810 -1;07481 -1;10980 -1;06432 -1;12595 -1;08936 -1;13396 -1;08685 -1;13506 -1;12037 -1;13986 -1;09204 -1;13709 -1;12156 -1;14262 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02097 B10176.0;05222 B10176.91;06432 B10176.92;07481 B10176.93;08936 B10176.94;08685 B10176.3;09204 B10176.4;12037 B10176.7;12156 B10176.8;09810 B10176.84;12595 B10176.85;10980 B10176.88;13396 B10176.89;13506 B10176.11;13709 B10176.12;13986 B10176.15;14262 B10176.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02087 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (47727) 67108864, degreeTerms% "02087 1;02093 -1;05285 -1;09831 -1;07481 -1;10980 -1;06481 -1;12616 -1;08936 -1;13396 -1;08734 -1;13553 -1;12037 -1;13986 -1;09245 -1;13756 -1;12156 -1;14262 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02093 B10176.0;05285 B10176.103;06481 B10176.96;07481 B10176.93;08936 B10176.94;08734 B10176.5;09245 B10176.6;12037 B10176.7;12156 B10176.8;09831 B10176.86;12616 B10176.87;10980 B10176.88;13396 B10176.89;13553 B10176.13;13756 B10176.14;13986 B10176.15;14262 B10176.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02087 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-667209) 67108864, degreeTerms% "02087 1;02102 -1;04579 -1;12390 -1;06432 -1;12595 -1;06481 -1;12616 -1;08936 -1;13396 -1;06704 -1;12923 -1;09204 -1;13709 -1;09245 -1;13756 -1;12156 -1;14262 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02102 B10176.0;04579 B10176.137;06432 B10176.92;06481 B10176.96;08936 B10176.94;06704 B10176.2;09204 B10176.4;09245 B10176.6;12156 B10176.8;12390 B10176.132;12595 B10176.85;12616 B10176.87;13396 B10176.89;12923 B10176.10;13709 B10176.12;13756 B10176.14;14262 B10176.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02087 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (37063) 33554432, degreeTerms% "02087 1;02090 -1;05858 -1;12790 -1;08685 -1;13506 -1;08734 -1;13553 -1;12037 -1;13986 -1;06704 -1;12923 -1;09204 -1;13709 -1;09245 -1;13756 -1;12156 -1;14262 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02090 B10176.0;05858 B10176.1;06704 B10176.2;08685 B10176.3;09204 B10176.4;08734 B10176.5;09245 B10176.6;12037 B10176.7;12156 B10176.8;12790 B10176.9;12923 B10176.10;13506 B10176.11;13709 B10176.12;13553 B10176.13;13756 B10176.14;13986 B10176.15;14262 B10176.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2344131) 67108864, degreeTerms% "08602 1;08608 -1;17778 -1;19530 -1;19533 -1;20943 -1;22699 -1;26746 -1;26749 -1;30762 -1;22913 -1;27001 -1;27003 -1;30999 -1;30444 -1;36799 -1;36808 -1;37916 -1;32033 -1;32157 -1;32159 -1;33121 -1;38132 -1;38148 -1;38150 -1;38225 -1;38251 -1;38339 -1;38341 -1;38438 -1;38486 -1;38596 -1;38598 -1;38714 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08608 B10176.17;17778 B10176.18;19530 B10176.19;19533 B10176.20;20943 B10176.21;22699 B10176.22;26746 B10176.23;26749 B10176.24;30762 B10176.25;22913 B10176.26;27001 B10176.108;27003 B10176.109;30999 B10176.29;30444 B10176.30;36799 B10176.31;36808 B10176.115;37916 B10176.33;32033 B10176.34;32157 B10176.35;32159 B10176.36;33121 B10176.37;38132 B10176.97;38148 B10176.98;38150 B10176.99;38225 B10176.41;38251 B10176.141;38339 B10176.43;38341 B10176.44;38438 B10176.45;38486 B10176.46;38596 B10176.47;38598 B10176.48;38714 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-774723) 33554432, degreeTerms% "08602 1;08607 -1;18120 -1;19530 -1;20014 -1;20943 -1;24712 -1;26746 -1;28102 -1;30762 -1;26522 -1;27001 -1;30878 -1;30999 -1;34720 -1;36799 -1;37863 -1;37916 -1;27511 -1;32157 -1;29678 -1;33121 -1;32216 -1;38148 -1;37010 -1;38225 -1;38263 -1;38339 -1;38387 -1;38438 -1;38502 -1;38596 -1;38653 -1;38714 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08607 B10176.17;18120 B10176.51;19530 B10176.19;20014 B10176.52;20943 B10176.21;24712 B10176.53;26746 B10176.23;28102 B10176.54;30762 B10176.25;26522 B10176.55;27001 B10176.108;30878 B10176.56;30999 B10176.29;34720 B10176.57;36799 B10176.31;37863 B10176.58;37916 B10176.33;27511 B10176.59;32157 B10176.35;29678 B10176.104;33121 B10176.37;32216 B10176.61;38148 B10176.98;37010 B10176.62;38225 B10176.41;38263 B10176.63;38339 B10176.43;38387 B10176.64;38438 B10176.45;38502 B10176.65;38596 B10176.47;38653 B10176.66;38714 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10272

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (190067) 67108864, degreeTerms% "08602 1;08606 -1;18125 -1;19533 -1;20014 -1;20943 -1;24724 -1;26749 -1;28102 -1;30762 -1;26526 -1;27003 -1;30878 -1;30999 -1;34732 -1;36808 -1;37863 -1;37916 -1;27516 -1;32159 -1;29678 -1;33121 -1;32225 -1;38150 -1;37010 -1;38225 -1;38271 -1;38341 -1;38387 -1;38438 -1;38516 -1;38598 -1;38653 -1;38714 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08606 B10176.17;18125 B10176.105;19533 B10176.20;20014 B10176.52;20943 B10176.21;24724 B10176.68;26749 B10176.24;28102 B10176.54;30762 B10176.25;26526 B10176.76;27003 B10176.109;30878 B10176.56;30999 B10176.29;34732 B10176.70;36808 B10176.115;37863 B10176.58;37916 B10176.33;27516 B10176.80;32159 B10176.36;29678 B10176.104;33121 B10176.37;32225 B10176.72;38150 B10176.99;37010 B10176.62;38225 B10176.41;38271 B10176.78;38341 B10176.44;38387 B10176.64;38438 B10176.45;38516 B10176.74;38598 B10176.48;38653 B10176.66;38714 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-83975) 8388608, degreeTerms% "08602 1;08605 -1;21653 -1;22699 -1;24712 -1;26746 -1;24724 -1;26749 -1;28102 -1;30762 -1;25069 -1;30444 -1;34720 -1;36799 -1;34732 -1;36808 -1;37863 -1;37916 -1;23530 -1;38132 -1;32216 -1;38148 -1;32225 -1;38150 -1;37010 -1;38225 -1;32340 -1;38486 -1;38502 -1;38596 -1;38516 -1;38598 -1;38653 -1;38714 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08605 B10176.17;21653 B10176.67;22699 B10176.22;24712 B10176.53;26746 B10176.23;24724 B10176.68;26749 B10176.24;28102 B10176.54;30762 B10176.25;25069 B10176.69;30444 B10176.30;34720 B10176.57;36799 B10176.31;34732 B10176.70;36808 B10176.115;37863 B10176.58;37916 B10176.33;23530 B10176.71;38132 B10176.97;32216 B10176.61;38148 B10176.98;32225 B10176.72;38150 B10176.99;37010 B10176.62;38225 B10176.41;32340 B10176.73;38486 B10176.46;38502 B10176.65;38596 B10176.47;38516 B10176.74;38598 B10176.48;38653 B10176.66;38714 B10176.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (309235) 67108864, degreeTerms% "08602 1;08604 -1;21925 -1;22913 -1;26522 -1;27001 -1;26526 -1;27003 -1;30878 -1;30999 -1;25069 -1;30444 -1;34720 -1;36799 -1;34732 -1;36808 -1;37863 -1;37916 -1;31305 -1;38251 -1;38263 -1;38339 -1;38271 -1;38341 -1;38387 -1;38438 -1;32340 -1;38486 -1;38502 -1;38596 -1;38516 -1;38598 -1;38653 -1;38714 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08604 B10176.17;21925 B10176.75;22913 B10176.26;26522 B10176.55;27001 B10176.108;26526 B10176.76;27003 B10176.109;30878 B10176.56;30999 B10176.29;25069 B10176.69;30444 B10176.30;34720 B10176.57;36799 B10176.31;34732 B10176.70;36808 B10176.115;37863 B10176.58;37916 B10176.33;31305 B10176.77;38251 B10176.141;38263 B10176.63;38339 B10176.43;38271 B10176.78;38341 B10176.44;38387 B10176.64;38438 B10176.45;32340 B10176.73;38486 B10176.46;38502 B10176.65;38596 B10176.47;38516 B10176.74;38598 B10176.48;38653 B10176.66;38714 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08602 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-85211) 16777216, degreeTerms% "08602 1;08603 -1;22668 -1;32033 -1;27511 -1;32157 -1;27516 -1;32159 -1;29678 -1;33121 -1;23530 -1;38132 -1;32216 -1;38148 -1;32225 -1;38150 -1;37010 -1;38225 -1;31305 -1;38251 -1;38263 -1;38339 -1;38271 -1;38341 -1;38387 -1;38438 -1;32340 -1;38486 -1;38502 -1;38596 -1;38516 -1;38598 -1;38653 -1;38714 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08603 B10176.17;22668 B10176.79;32033 B10176.34;27511 B10176.59;32157 B10176.35;27516 B10176.80;32159 B10176.36;29678 B10176.104;33121 B10176.37;23530 B10176.71;38132 B10176.97;32216 B10176.61;38148 B10176.98;32225 B10176.72;38150 B10176.99;37010 B10176.62;38225 B10176.41;31305 B10176.77;38251 B10176.141;38263 B10176.63;38339 B10176.43;38271 B10176.78;38341 B10176.44;38387 B10176.64;38438 B10176.45;32340 B10176.73;38486 B10176.46;38502 B10176.65;38596 B10176.47;38516 B10176.74;38598 B10176.48;38653 B10176.66;38714 B10176.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1692277) 67108864, degreeTerms% "00541 1;00561 -1;01465 -1;01760 -1;02846 -1;03310 -1;02807 -1;03287 -1;03549 -1;03666 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00561 B10176.125;01465 B10176.117;01760 B10176.118;02807 B10176.119;03287 B10176.120;02846 B10176.121;03310 B10176.122;03549 B10176.123;03666 B10176.124"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-558191) 33554432, degreeTerms% "00541 1;00551 -1;01502 -1;01760 -1;02888 -1;03310 -1;02862 -1;03287 -1;03562 -1;03666 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00551 B10176.125;01502 B10176.140;01760 B10176.118;02862 B10176.131;03287 B10176.120;02888 B10176.127;03310 B10176.122;03562 B10176.129;03666 B10176.124"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-10051161) 67108864, degreeTerms% "00541 1;00542 -1;02233 -1;02846 -1;02888 -1;03310 -1;03207 -1;03549 -1;03562 -1;03666 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00542 B10176.125;02233 B10176.126;02846 B10176.121;02888 B10176.127;03310 B10176.122;03207 B10176.128;03549 B10176.123;03562 B10176.129;03666 B10176.124"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00541 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-52397) 33554432, degreeTerms% "00541 1;00545 -1;02089 -1;02807 -1;02862 -1;03287 -1;03207 -1;03549 -1;03562 -1;03666 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00545 B10176.125;02089 B10176.130;02807 B10176.119;02862 B10176.131;03287 B10176.120;03207 B10176.128;03549 B10176.123;03562 B10176.129;03666 B10176.124"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02219 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4667043) 67108864, degreeTerms% "02219 1;02220 -1;08615 -1;09824 -1;09838 -1;10986 -1;12429 -1;12609 -1;12623 -1;13403 -1;12794 -1;13607 -1;13612 -1;14032 -1;13018 -1;13810 -1;13815 -1;14308 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02220 B10176.0;08615 B10176.82;12429 B10176.132;09824 B10176.84;12609 B10176.85;09838 B10176.86;12623 B10176.87;10986 B10176.88;13403 B10176.89;12794 B10176.106;13018 B10176.10;13607 B10176.11;13810 B10176.12;13612 B10176.135;13815 B10176.136;14032 B10176.15;14308 B10176.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02219 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-685749) 67108864, degreeTerms% "02219 1;02229 -1;05271 -1;09824 -1;07488 -1;10986 -1;06593 -1;12609 -1;09042 -1;13403 -1;08811 -1;13607 -1;12090 -1;14032 -1;09305 -1;13810 -1;12211 -1;14308 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02229 B10176.0;05271 B10176.91;06593 B10176.92;07488 B10176.93;09042 B10176.94;08811 B10176.3;09305 B10176.4;12090 B10176.7;12211 B10176.8;09824 B10176.84;12609 B10176.85;10986 B10176.88;13403 B10176.89;13607 B10176.11;13810 B10176.12;14032 B10176.15;14308 B10176.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02219 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-75627) 33554432, degreeTerms% "02219 1;02225 -1;05299 -1;09838 -1;07488 -1;10986 -1;06607 -1;12623 -1;09042 -1;13403 -1;08853 -1;13612 -1;12090 -1;14032 -1;09332 -1;13815 -1;12211 -1;14308 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02225 B10176.0;05299 B10176.103;06607 B10176.96;07488 B10176.93;09042 B10176.94;08853 B10176.5;09332 B10176.6;12090 B10176.7;12211 B10176.8;09838 B10176.86;12623 B10176.87;10986 B10176.88;13403 B10176.89;13612 B10176.135;13815 B10176.136;14032 B10176.15;14308 B10176.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02219 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1581795) 67108864, degreeTerms% "02219 1;02234 -1;04626 -1;12429 -1;06593 -1;12609 -1;06607 -1;12623 -1;09042 -1;13403 -1;06787 -1;13018 -1;09305 -1;13810 -1;09332 -1;13815 -1;12211 -1;14308 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02234 B10176.0;04626 B10176.137;06593 B10176.92;06607 B10176.96;09042 B10176.94;06787 B10176.2;09305 B10176.4;09332 B10176.6;12211 B10176.8;12429 B10176.132;12609 B10176.85;12623 B10176.87;13403 B10176.89;13018 B10176.10;13810 B10176.12;13815 B10176.136;14308 B10176.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02219 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-81017) 67108864, degreeTerms% "02219 1;02222 -1;05859 -1;12794 -1;08811 -1;13607 -1;08853 -1;13612 -1;12090 -1;14032 -1;06787 -1;13018 -1;09305 -1;13810 -1;09332 -1;13815 -1;12211 -1;14308 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02222 B10176.0;05859 B10176.107;06787 B10176.2;08811 B10176.3;09305 B10176.4;08853 B10176.5;09332 B10176.6;12090 B10176.7;12211 B10176.8;12794 B10176.106;13018 B10176.10;13607 B10176.11;13810 B10176.12;13612 B10176.135;13815 B10176.136;14032 B10176.15;14308 B10176.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-749079) 33554432, degreeTerms% "08609 1;08615 -1;17779 -1;19531 -1;19534 -1;20944 -1;22706 -1;26748 -1;26750 -1;30763 -1;22906 -1;26999 -1;27002 -1;30998 -1;30452 -1;36805 -1;36809 -1;37917 -1;32034 -1;32158 -1;32160 -1;33122 -1;38133 -1;38149 -1;38151 -1;38226 -1;38251 -1;38340 -1;38342 -1;38439 -1;38487 -1;38597 -1;38599 -1;38715 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08615 B10176.17;17779 B10176.18;19531 B10176.19;19534 B10176.20;20944 B10176.21;22706 B10176.22;26748 B10176.23;26750 B10176.24;30763 B10176.25;22906 B10176.26;26999 B10176.108;27002 B10176.109;30998 B10176.29;30452 B10176.30;36805 B10176.31;36809 B10176.115;37917 B10176.33;32034 B10176.34;32158 B10176.35;32160 B10176.36;33122 B10176.37;38133 B10176.97;38149 B10176.98;38151 B10176.99;38226 B10176.41;38251 B10176.42;38340 B10176.43;38342 B10176.44;38439 B10176.45;38487 B10176.46;38597 B10176.47;38599 B10176.48;38715 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1486143) 16777216, degreeTerms% "08609 1;08614 -1;18121 -1;19531 -1;20015 -1;20944 -1;24721 -1;26748 -1;28104 -1;30763 -1;26515 -1;26999 -1;30877 -1;30998 -1;34738 -1;36805 -1;37864 -1;37917 -1;27512 -1;32158 -1;29679 -1;33122 -1;32256 -1;38149 -1;37011 -1;38226 -1;38284 -1;38340 -1;38388 -1;38439 -1;38529 -1;38597 -1;38654 -1;38715 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08614 B10176.17;18121 B10176.51;19531 B10176.19;20015 B10176.52;20944 B10176.21;24721 B10176.53;26748 B10176.23;28104 B10176.54;30763 B10176.25;26515 B10176.55;26999 B10176.108;30877 B10176.56;30998 B10176.29;34738 B10176.57;36805 B10176.31;37864 B10176.58;37917 B10176.33;27512 B10176.59;32158 B10176.35;29679 B10176.60;33122 B10176.37;32256 B10176.61;38149 B10176.98;37011 B10176.62;38226 B10176.41;38284 B10176.110;38340 B10176.43;38388 B10176.64;38439 B10176.45;38529 B10176.111;38597 B10176.47;38654 B10176.66;38715 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2186769) 67108864, degreeTerms% "08609 1;08613 -1;18126 -1;19534 -1;20015 -1;20944 -1;24727 -1;26750 -1;28104 -1;30763 -1;26524 -1;27002 -1;30877 -1;30998 -1;34743 -1;36809 -1;37864 -1;37917 -1;27517 -1;32160 -1;29679 -1;33122 -1;32258 -1;38151 -1;37011 -1;38226 -1;38285 -1;38342 -1;38388 -1;38439 -1;38530 -1;38599 -1;38654 -1;38715 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08613 B10176.17;18126 B10176.105;19534 B10176.20;20015 B10176.52;20944 B10176.21;24727 B10176.68;26750 B10176.24;28104 B10176.54;30763 B10176.25;26524 B10176.76;27002 B10176.109;30877 B10176.56;30998 B10176.29;34743 B10176.70;36809 B10176.115;37864 B10176.58;37917 B10176.33;27517 B10176.80;32160 B10176.36;29679 B10176.60;33122 B10176.37;32258 B10176.72;38151 B10176.99;37011 B10176.62;38226 B10176.41;38285 B10176.113;38342 B10176.44;38388 B10176.64;38439 B10176.45;38530 B10176.112;38599 B10176.48;38654 B10176.66;38715 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (23539) 67108864, degreeTerms% "08609 1;08612 -1;21664 -1;22706 -1;24721 -1;26748 -1;24727 -1;26750 -1;28104 -1;30763 -1;25079 -1;30452 -1;34738 -1;36805 -1;34743 -1;36809 -1;37864 -1;37917 -1;23544 -1;38133 -1;32256 -1;38149 -1;32258 -1;38151 -1;37011 -1;38226 -1;32366 -1;38487 -1;38529 -1;38597 -1;38530 -1;38599 -1;38654 -1;38715 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08612 B10176.17;21664 B10176.67;22706 B10176.22;24721 B10176.53;26748 B10176.23;24727 B10176.68;26750 B10176.24;28104 B10176.54;30763 B10176.25;25079 B10176.69;30452 B10176.30;34738 B10176.57;36805 B10176.31;34743 B10176.70;36809 B10176.115;37864 B10176.58;37917 B10176.33;23544 B10176.71;38133 B10176.97;32256 B10176.61;38149 B10176.98;32258 B10176.72;38151 B10176.99;37011 B10176.62;38226 B10176.41;32366 B10176.73;38487 B10176.46;38529 B10176.111;38597 B10176.47;38530 B10176.112;38599 B10176.48;38654 B10176.66;38715 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1092133) 33554432, degreeTerms% "08609 1;08611 -1;21910 -1;22906 -1;26515 -1;26999 -1;26524 -1;27002 -1;30877 -1;30998 -1;25079 -1;30452 -1;34738 -1;36805 -1;34743 -1;36809 -1;37864 -1;37917 -1;31305 -1;38251 -1;38284 -1;38340 -1;38285 -1;38342 -1;38388 -1;38439 -1;32366 -1;38487 -1;38529 -1;38597 -1;38530 -1;38599 -1;38654 -1;38715 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08611 B10176.17;21910 B10176.75;22906 B10176.26;26515 B10176.55;26999 B10176.108;26524 B10176.76;27002 B10176.109;30877 B10176.56;30998 B10176.29;25079 B10176.69;30452 B10176.30;34738 B10176.57;36805 B10176.31;34743 B10176.70;36809 B10176.115;37864 B10176.58;37917 B10176.33;31305 B10176.81;38251 B10176.42;38284 B10176.110;38340 B10176.43;38285 B10176.113;38342 B10176.44;38388 B10176.64;38439 B10176.45;32366 B10176.73;38487 B10176.46;38529 B10176.111;38597 B10176.47;38530 B10176.112;38599 B10176.48;38654 B10176.66;38715 B10176.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08609 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2227319) 67108864, degreeTerms% "08609 1;08610 -1;22675 -1;32034 -1;27512 -1;32158 -1;27517 -1;32160 -1;29679 -1;33122 -1;23544 -1;38133 -1;32256 -1;38149 -1;32258 -1;38151 -1;37011 -1;38226 -1;31305 -1;38251 -1;38284 -1;38340 -1;38285 -1;38342 -1;38388 -1;38439 -1;32366 -1;38487 -1;38529 -1;38597 -1;38530 -1;38599 -1;38654 -1;38715 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08610 B10176.17;22675 B10176.79;32034 B10176.34;27512 B10176.59;32158 B10176.35;27517 B10176.80;32160 B10176.36;29679 B10176.60;33122 B10176.37;23544 B10176.71;38133 B10176.97;32256 B10176.61;38149 B10176.98;32258 B10176.72;38151 B10176.99;37011 B10176.62;38226 B10176.41;31305 B10176.81;38251 B10176.42;38284 B10176.110;38340 B10176.43;38285 B10176.113;38342 B10176.44;38388 B10176.64;38439 B10176.45;32366 B10176.73;38487 B10176.46;38529 B10176.111;38597 B10176.47;38530 B10176.112;38599 B10176.48;38654 B10176.66;38715 B10176.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1739685) 33554432, degreeTerms% "00579 1;00598 -1;01526 -1;01779 -1;02795 -1;03341 -1;02927 -1;03465 -1;03527 -1;03705 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00598 B10176.125;01526 B10176.117;01779 B10176.138;02795 B10176.142;03341 B10176.120;02927 B10176.143;03465 B10176.139;03527 B10176.144;03705 B10176.124"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1334511) 33554432, degreeTerms% "00579 1;00588 -1;01663 -1;01779 -1;03025 -1;03341 -1;03056 -1;03465 -1;03606 -1;03705 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00588 B10176.125;01663 B10176.140;01779 B10176.138;03025 B10176.131;03341 B10176.120;03056 B10176.127;03465 B10176.139;03606 B10176.129;03705 B10176.124"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-562101) 67108864, degreeTerms% "00579 1;00582 -1;02043 -1;02795 -1;03025 -1;03341 -1;03104 -1;03527 -1;03606 -1;03705 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00582 B10176.125;02043 B10176.130;02795 B10176.142;03025 B10176.131;03341 B10176.120;03104 B10176.128;03527 B10176.144;03606 B10176.129;03705 B10176.124"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00579 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-336317) 67108864, degreeTerms% "00579 1;00580 -1;02242 -1;02927 -1;03056 -1;03465 -1;03104 -1;03527 -1;03606 -1;03705 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00580 B10176.125;02242 B10176.126;02927 B10176.143;03056 B10176.127;03465 B10176.139;03104 B10176.128;03527 B10176.144;03606 B10176.129;03705 B10176.124"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02029 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (149) 67108864, degreeTerms% "02029 1;02030 -1;08622 -1;09859 -1;09985 -1;10999 -1;12373 -1;12647 -1;12672 -1;13417 -1;12747 -1;13459 -1;13520 -1;13966 -1;12875 -1;13662 -1;13723 -1;14242 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02030 B10176.0;08622 B10176.82;12373 B10176.132;09859 B10176.84;12647 B10176.100;09985 B10176.86;12672 B10176.101;10999 B10176.88;13417 B10176.102;12747 B10176.9;12875 B10176.10;13459 B10176.11;13662 B10176.12;13520 B10176.13;13723 B10176.14;13966 B10176.15;14242 B10176.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02029 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-732253) 33554432, degreeTerms% "02029 1;02039 -1;05215 -1;09859 -1;07499 -1;10999 -1;06404 -1;12647 -1;08909 -1;13417 -1;08657 -1;13459 -1;12020 -1;13966 -1;09179 -1;13662 -1;12138 -1;14242 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02039 B10176.0;05215 B10176.91;06404 B10176.92;07499 B10176.93;08909 B10176.94;08657 B10176.3;09179 B10176.4;12020 B10176.7;12138 B10176.8;09859 B10176.84;12647 B10176.100;10999 B10176.88;13417 B10176.102;13459 B10176.11;13662 B10176.12;13966 B10176.15;14242 B10176.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02029 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-200677) 67108864, degreeTerms% "02029 1;02035 -1;05369 -1;09985 -1;07499 -1;10999 -1;06460 -1;12672 -1;08909 -1;13417 -1;08713 -1;13520 -1;12020 -1;13966 -1;09218 -1;13723 -1;12138 -1;14242 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02035 B10176.0;05369 B10176.103;06460 B10176.96;07499 B10176.93;08909 B10176.94;08713 B10176.5;09218 B10176.6;12020 B10176.7;12138 B10176.8;09985 B10176.86;12672 B10176.101;10999 B10176.88;13417 B10176.102;13520 B10176.13;13723 B10176.14;13966 B10176.15;14242 B10176.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02029 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (96805) 8388608, degreeTerms% "02029 1;02044 -1;04561 -1;12373 -1;06404 -1;12647 -1;06460 -1;12672 -1;08909 -1;13417 -1;06656 -1;12875 -1;09179 -1;13662 -1;09218 -1;13723 -1;12138 -1;14242 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02044 B10176.0;04561 B10176.137;06404 B10176.92;06460 B10176.96;08909 B10176.94;06656 B10176.2;09179 B10176.4;09218 B10176.6;12138 B10176.8;12373 B10176.132;12647 B10176.100;12672 B10176.101;13417 B10176.102;12875 B10176.10;13662 B10176.12;13723 B10176.14;14242 B10176.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02029 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1453789) 67108864, degreeTerms% "02029 1;02032 -1;05822 -1;12747 -1;08657 -1;13459 -1;08713 -1;13520 -1;12020 -1;13966 -1;06656 -1;12875 -1;09179 -1;13662 -1;09218 -1;13723 -1;12138 -1;14242 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02032 B10176.0;05822 B10176.1;06656 B10176.2;08657 B10176.3;09179 B10176.4;08713 B10176.5;09218 B10176.6;12020 B10176.7;12138 B10176.8;12747 B10176.9;12875 B10176.10;13459 B10176.11;13662 B10176.12;13520 B10176.13;13723 B10176.14;13966 B10176.15;14242 B10176.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3544591) 67108864, degreeTerms% "08616 1;08622 -1;17780 -1;19535 -1;19547 -1;20945 -1;22696 -1;26752 -1;26767 -1;30765 -1;22914 -1;27005 -1;27012 -1;31013 -1;30438 -1;36796 -1;36813 -1;37918 -1;32038 -1;32174 -1;32189 -1;33137 -1;38137 -1;38162 -1;38176 -1;38227 -1;38252 -1;38343 -1;38350 -1;38440 -1;38488 -1;38600 -1;38607 -1;38716 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08622 B10176.17;17780 B10176.18;19535 B10176.19;19547 B10176.20;20945 B10176.21;22696 B10176.22;26752 B10176.23;26767 B10176.24;30765 B10176.25;22914 B10176.26;27005 B10176.27;27012 B10176.109;31013 B10176.29;30438 B10176.30;36796 B10176.31;36813 B10176.32;37918 B10176.33;32038 B10176.34;32174 B10176.35;32189 B10176.36;33137 B10176.37;38137 B10176.97;38162 B10176.98;38176 B10176.99;38227 B10176.41;38252 B10176.141;38343 B10176.43;38350 B10176.44;38440 B10176.45;38488 B10176.46;38600 B10176.47;38607 B10176.48;38716 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1079653) 33554432, degreeTerms% "08616 1;08621 -1;18127 -1;19535 -1;20018 -1;20945 -1;24711 -1;26752 -1;28108 -1;30765 -1;26527 -1;27005 -1;30887 -1;31013 -1;34716 -1;36796 -1;37867 -1;37918 -1;27519 -1;32174 -1;29682 -1;33137 -1;32210 -1;38162 -1;37015 -1;38227 -1;38256 -1;38343 -1;38389 -1;38440 -1;38494 -1;38600 -1;38655 -1;38716 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08621 B10176.17;18127 B10176.51;19535 B10176.19;20018 B10176.52;20945 B10176.21;24711 B10176.53;26752 B10176.23;28108 B10176.54;30765 B10176.25;26527 B10176.55;27005 B10176.27;30887 B10176.56;31013 B10176.29;34716 B10176.57;36796 B10176.31;37867 B10176.58;37918 B10176.33;27519 B10176.59;32174 B10176.35;29682 B10176.104;33137 B10176.37;32210 B10176.61;38162 B10176.98;37015 B10176.62;38227 B10176.41;38256 B10176.63;38343 B10176.43;38389 B10176.64;38440 B10176.45;38494 B10176.65;38600 B10176.47;38655 B10176.66;38716 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (109151) 16777216, degreeTerms% "08616 1;08620 -1;18152 -1;19547 -1;20018 -1;20945 -1;24746 -1;26767 -1;28108 -1;30765 -1;26541 -1;27012 -1;30887 -1;31013 -1;34729 -1;36813 -1;37867 -1;37918 -1;27549 -1;32189 -1;29682 -1;33137 -1;32220 -1;38176 -1;37015 -1;38227 -1;38266 -1;38350 -1;38389 -1;38440 -1;38511 -1;38607 -1;38655 -1;38716 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08620 B10176.17;18152 B10176.105;19547 B10176.20;20018 B10176.52;20945 B10176.21;24746 B10176.68;26767 B10176.24;28108 B10176.54;30765 B10176.25;26541 B10176.76;27012 B10176.109;30887 B10176.56;31013 B10176.29;34729 B10176.70;36813 B10176.32;37867 B10176.58;37918 B10176.33;27549 B10176.80;32189 B10176.36;29682 B10176.104;33137 B10176.37;32220 B10176.72;38176 B10176.99;37015 B10176.62;38227 B10176.41;38266 B10176.78;38350 B10176.44;38389 B10176.64;38440 B10176.45;38511 B10176.74;38607 B10176.48;38655 B10176.66;38716 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-229177) 8388608, degreeTerms% "08616 1;08619 -1;21649 -1;22696 -1;24711 -1;26752 -1;24746 -1;26767 -1;28108 -1;30765 -1;25062 -1;30438 -1;34716 -1;36796 -1;34729 -1;36813 -1;37867 -1;37918 -1;23526 -1;38137 -1;32210 -1;38162 -1;32220 -1;38176 -1;37015 -1;38227 -1;32331 -1;38488 -1;38494 -1;38600 -1;38511 -1;38607 -1;38655 -1;38716 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08619 B10176.17;21649 B10176.67;22696 B10176.22;24711 B10176.53;26752 B10176.23;24746 B10176.68;26767 B10176.24;28108 B10176.54;30765 B10176.25;25062 B10176.69;30438 B10176.30;34716 B10176.57;36796 B10176.31;34729 B10176.70;36813 B10176.32;37867 B10176.58;37918 B10176.33;23526 B10176.71;38137 B10176.97;32210 B10176.61;38162 B10176.98;32220 B10176.72;38176 B10176.99;37015 B10176.62;38227 B10176.41;32331 B10176.73;38488 B10176.46;38494 B10176.65;38600 B10176.47;38511 B10176.74;38607 B10176.48;38655 B10176.66;38716 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10288
end
end

/- ENReplay.Batches.Degree.B0161 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (735531) 67108864, degreeTerms% "08616 1;08618 -1;21923 -1;22914 -1;26527 -1;27005 -1;26541 -1;27012 -1;30887 -1;31013 -1;25062 -1;30438 -1;34716 -1;36796 -1;34729 -1;36813 -1;37867 -1;37918 -1;31299 -1;38252 -1;38256 -1;38343 -1;38266 -1;38350 -1;38389 -1;38440 -1;32331 -1;38488 -1;38494 -1;38600 -1;38511 -1;38607 -1;38655 -1;38716 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08618 B10176.17;21923 B10176.75;22914 B10176.26;26527 B10176.55;27005 B10176.27;26541 B10176.76;27012 B10176.109;30887 B10176.56;31013 B10176.29;25062 B10176.69;30438 B10176.30;34716 B10176.57;36796 B10176.31;34729 B10176.70;36813 B10176.32;37867 B10176.58;37918 B10176.33;31299 B10176.77;38252 B10176.141;38256 B10176.63;38343 B10176.43;38266 B10176.78;38350 B10176.44;38389 B10176.64;38440 B10176.45;32331 B10176.73;38488 B10176.46;38494 B10176.65;38600 B10176.47;38511 B10176.74;38607 B10176.48;38655 B10176.66;38716 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08616 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1588971) 33554432, degreeTerms% "08616 1;08617 -1;22665 -1;32038 -1;27519 -1;32174 -1;27549 -1;32189 -1;29682 -1;33137 -1;23526 -1;38137 -1;32210 -1;38162 -1;32220 -1;38176 -1;37015 -1;38227 -1;31299 -1;38252 -1;38256 -1;38343 -1;38266 -1;38350 -1;38389 -1;38440 -1;32331 -1;38488 -1;38494 -1;38600 -1;38511 -1;38607 -1;38655 -1;38716 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08617 B10176.17;22665 B10176.79;32038 B10176.34;27519 B10176.59;32174 B10176.35;27549 B10176.80;32189 B10176.36;29682 B10176.104;33137 B10176.37;23526 B10176.71;38137 B10176.97;32210 B10176.61;38162 B10176.98;32220 B10176.72;38176 B10176.99;37015 B10176.62;38227 B10176.41;31299 B10176.77;38252 B10176.141;38256 B10176.63;38343 B10176.43;38266 B10176.78;38350 B10176.44;38389 B10176.64;38440 B10176.45;32331 B10176.73;38488 B10176.46;38494 B10176.65;38600 B10176.47;38511 B10176.74;38607 B10176.48;38655 B10176.66;38716 B10176.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1007847) 16777216, degreeTerms% "00611 1;00624 -1;01544 -1;01794 -1;02829 -1;03378 -1;02822 -1;03373 -1;03540 -1;03719 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00624 B10176.125;01544 B10176.117;01794 B10176.138;02822 B10176.142;03373 B10176.120;02829 B10176.143;03378 B10176.139;03540 B10176.144;03719 B10176.124"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1449139) 16777216, degreeTerms% "00611 1;00617 -1;01681 -1;01794 -1;03040 -1;03378 -1;03035 -1;03373 -1;03617 -1;03719 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00617 B10176.125;01681 B10176.140;01794 B10176.138;03035 B10176.131;03373 B10176.120;03040 B10176.127;03378 B10176.139;03617 B10176.129;03719 B10176.124"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4632887) 67108864, degreeTerms% "00611 1;00612 -1;02122 -1;02829 -1;03040 -1;03378 -1;03157 -1;03540 -1;03617 -1;03719 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00612 B10176.125;02122 B10176.126;02829 B10176.143;03040 B10176.127;03378 B10176.139;03157 B10176.128;03540 B10176.144;03617 B10176.129;03719 B10176.124"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00611 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1014603) 16777216, degreeTerms% "00611 1;00614 -1;02110 -1;02822 -1;03035 -1;03373 -1;03157 -1;03540 -1;03617 -1;03719 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00614 B10176.125;02110 B10176.130;02822 B10176.142;03035 B10176.131;03373 B10176.120;03157 B10176.128;03540 B10176.144;03617 B10176.129;03719 B10176.124"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (64953) 67108864, degreeTerms% "02108 1;02109 -1;08629 -1;09873 -1;09992 -1;11012 -1;12396 -1;12659 -1;12704 -1;13428 -1;12781 -1;13499 -1;13560 -1;13993 -1;12909 -1;13702 -1;13763 -1;14269 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02109 B10176.0;08629 B10176.82;12396 B10176.132;09873 B10176.84;12659 B10176.85;09992 B10176.86;12704 B10176.101;11012 B10176.88;13428 B10176.89;12781 B10176.9;12909 B10176.10;13499 B10176.11;13702 B10176.12;13560 B10176.13;13763 B10176.14;13993 B10176.15;14269 B10176.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (354999) 67108864, degreeTerms% "02108 1;02118 -1;05229 -1;09873 -1;07506 -1;11012 -1;06439 -1;12659 -1;08950 -1;13428 -1;08678 -1;13499 -1;12043 -1;13993 -1;09198 -1;13702 -1;12163 -1;14269 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02118 B10176.0;05229 B10176.91;06439 B10176.92;07506 B10176.93;08950 B10176.94;08678 B10176.3;09198 B10176.4;12043 B10176.7;12163 B10176.8;09873 B10176.84;12659 B10176.85;11012 B10176.88;13428 B10176.89;13499 B10176.11;13702 B10176.12;13993 B10176.15;14269 B10176.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-225261) 67108864, degreeTerms% "02108 1;02114 -1;05383 -1;09992 -1;07506 -1;11012 -1;06502 -1;12704 -1;08950 -1;13428 -1;08748 -1;13560 -1;12043 -1;13993 -1;09259 -1;13763 -1;12163 -1;14269 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02114 B10176.0;05383 B10176.103;06502 B10176.96;07506 B10176.93;08950 B10176.94;08748 B10176.5;09259 B10176.6;12043 B10176.7;12163 B10176.8;09992 B10176.86;12704 B10176.101;11012 B10176.88;13428 B10176.89;13560 B10176.13;13763 B10176.14;13993 B10176.15;14269 B10176.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-143019) 67108864, degreeTerms% "02108 1;02123 -1;04585 -1;12396 -1;06439 -1;12659 -1;06502 -1;12704 -1;08950 -1;13428 -1;06683 -1;12909 -1;09198 -1;13702 -1;09259 -1;13763 -1;12163 -1;14269 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02123 B10176.0;04585 B10176.137;06439 B10176.92;06502 B10176.96;08950 B10176.94;06683 B10176.2;09198 B10176.4;09259 B10176.6;12163 B10176.8;12396 B10176.132;12659 B10176.85;12704 B10176.101;13428 B10176.89;12909 B10176.10;13702 B10176.12;13763 B10176.14;14269 B10176.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02108 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-234075) 16777216, degreeTerms% "02108 1;02111 -1;05842 -1;12781 -1;08678 -1;13499 -1;08748 -1;13560 -1;12043 -1;13993 -1;06683 -1;12909 -1;09198 -1;13702 -1;09259 -1;13763 -1;12163 -1;14269 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02111 B10176.0;05842 B10176.1;06683 B10176.2;08678 B10176.3;09198 B10176.4;08748 B10176.5;09259 B10176.6;12043 B10176.7;12163 B10176.8;12781 B10176.9;12909 B10176.10;13499 B10176.11;13702 B10176.12;13560 B10176.13;13763 B10176.14;13993 B10176.15;14269 B10176.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (24493) 67108864, degreeTerms% "08623 1;08629 -1;17781 -1;19536 -1;19548 -1;20947 -1;22700 -1;26754 -1;26768 -1;30767 -1;22907 -1;27000 -1;27011 -1;31009 -1;30441 -1;36797 -1;36815 -1;37919 -1;32039 -1;32175 -1;32190 -1;33138 -1;38138 -1;38163 -1;38177 -1;38228 -1;38253 -1;38344 -1;38351 -1;38441 -1;38489 -1;38601 -1;38608 -1;38717 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08629 B10176.17;17781 B10176.18;19536 B10176.19;19548 B10176.20;20947 B10176.21;22700 B10176.22;26754 B10176.23;26768 B10176.24;30767 B10176.25;22907 B10176.26;27000 B10176.27;27011 B10176.109;31009 B10176.29;30441 B10176.30;36797 B10176.31;36815 B10176.32;37919 B10176.33;32039 B10176.34;32175 B10176.35;32190 B10176.36;33138 B10176.37;38138 B10176.97;38163 B10176.98;38177 B10176.99;38228 B10176.41;38253 B10176.42;38344 B10176.43;38351 B10176.44;38441 B10176.45;38489 B10176.46;38601 B10176.47;38608 B10176.48;38717 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1433) 4194304, degreeTerms% "08623 1;08628 -1;18128 -1;19536 -1;20019 -1;20947 -1;24713 -1;26754 -1;28110 -1;30767 -1;26516 -1;27000 -1;30882 -1;31009 -1;34719 -1;36797 -1;37868 -1;37919 -1;27520 -1;32175 -1;29684 -1;33138 -1;32217 -1;38163 -1;37017 -1;38228 -1;38261 -1;38344 -1;38390 -1;38441 -1;38500 -1;38601 -1;38656 -1;38717 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08628 B10176.17;18128 B10176.51;19536 B10176.19;20019 B10176.52;20947 B10176.21;24713 B10176.53;26754 B10176.23;28110 B10176.54;30767 B10176.25;26516 B10176.55;27000 B10176.27;30882 B10176.56;31009 B10176.29;34719 B10176.57;36797 B10176.31;37868 B10176.58;37919 B10176.33;27520 B10176.59;32175 B10176.35;29684 B10176.104;33138 B10176.37;32217 B10176.61;38163 B10176.98;37017 B10176.62;38228 B10176.41;38261 B10176.63;38344 B10176.43;38390 B10176.64;38441 B10176.45;38500 B10176.65;38601 B10176.47;38656 B10176.66;38717 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-335441) 67108864, degreeTerms% "08623 1;08627 -1;18153 -1;19548 -1;20019 -1;20947 -1;24749 -1;26768 -1;28110 -1;30767 -1;26538 -1;27011 -1;30882 -1;31009 -1;34734 -1;36815 -1;37868 -1;37919 -1;27550 -1;32190 -1;29684 -1;33138 -1;32228 -1;38177 -1;37017 -1;38228 -1;38273 -1;38351 -1;38390 -1;38441 -1;38518 -1;38608 -1;38656 -1;38717 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08627 B10176.17;18153 B10176.105;19548 B10176.20;20019 B10176.52;20947 B10176.21;24749 B10176.68;26768 B10176.24;28110 B10176.54;30767 B10176.25;26538 B10176.76;27011 B10176.109;30882 B10176.56;31009 B10176.29;34734 B10176.70;36815 B10176.32;37868 B10176.58;37919 B10176.33;27550 B10176.80;32190 B10176.36;29684 B10176.104;33138 B10176.37;32228 B10176.72;38177 B10176.99;37017 B10176.62;38228 B10176.41;38273 B10176.78;38351 B10176.44;38390 B10176.64;38441 B10176.45;38518 B10176.74;38608 B10176.48;38656 B10176.66;38717 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1533417) 67108864, degreeTerms% "08623 1;08626 -1;21654 -1;22700 -1;24713 -1;26754 -1;24749 -1;26768 -1;28110 -1;30767 -1;25065 -1;30441 -1;34719 -1;36797 -1;34734 -1;36815 -1;37868 -1;37919 -1;23531 -1;38138 -1;32217 -1;38163 -1;32228 -1;38177 -1;37017 -1;38228 -1;32337 -1;38489 -1;38500 -1;38601 -1;38518 -1;38608 -1;38656 -1;38717 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08626 B10176.17;21654 B10176.67;22700 B10176.22;24713 B10176.53;26754 B10176.23;24749 B10176.68;26768 B10176.24;28110 B10176.54;30767 B10176.25;25065 B10176.69;30441 B10176.30;34719 B10176.57;36797 B10176.31;34734 B10176.70;36815 B10176.32;37868 B10176.58;37919 B10176.33;23531 B10176.71;38138 B10176.97;32217 B10176.61;38163 B10176.98;32228 B10176.72;38177 B10176.99;37017 B10176.62;38228 B10176.41;32337 B10176.73;38489 B10176.46;38500 B10176.65;38601 B10176.47;38518 B10176.74;38608 B10176.48;38656 B10176.66;38717 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1423355) 67108864, degreeTerms% "08623 1;08625 -1;21908 -1;22907 -1;26516 -1;27000 -1;26538 -1;27011 -1;30882 -1;31009 -1;25065 -1;30441 -1;34719 -1;36797 -1;34734 -1;36815 -1;37868 -1;37919 -1;31302 -1;38253 -1;38261 -1;38344 -1;38273 -1;38351 -1;38390 -1;38441 -1;32337 -1;38489 -1;38500 -1;38601 -1;38518 -1;38608 -1;38656 -1;38717 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08625 B10176.17;21908 B10176.75;22907 B10176.26;26516 B10176.55;27000 B10176.27;26538 B10176.76;27011 B10176.109;30882 B10176.56;31009 B10176.29;25065 B10176.69;30441 B10176.30;34719 B10176.57;36797 B10176.31;34734 B10176.70;36815 B10176.32;37868 B10176.58;37919 B10176.33;31302 B10176.77;38253 B10176.42;38261 B10176.63;38344 B10176.43;38273 B10176.78;38351 B10176.44;38390 B10176.64;38441 B10176.45;32337 B10176.73;38489 B10176.46;38500 B10176.65;38601 B10176.47;38518 B10176.74;38608 B10176.48;38656 B10176.66;38717 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08623 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (363907) 16777216, degreeTerms% "08623 1;08624 -1;22669 -1;32039 -1;27520 -1;32175 -1;27550 -1;32190 -1;29684 -1;33138 -1;23531 -1;38138 -1;32217 -1;38163 -1;32228 -1;38177 -1;37017 -1;38228 -1;31302 -1;38253 -1;38261 -1;38344 -1;38273 -1;38351 -1;38390 -1;38441 -1;32337 -1;38489 -1;38500 -1;38601 -1;38518 -1;38608 -1;38656 -1;38717 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08624 B10176.17;22669 B10176.79;32039 B10176.34;27520 B10176.59;32175 B10176.35;27550 B10176.80;32190 B10176.36;29684 B10176.104;33138 B10176.37;23531 B10176.71;38138 B10176.97;32217 B10176.61;38163 B10176.98;32228 B10176.72;38177 B10176.99;37017 B10176.62;38228 B10176.41;31302 B10176.77;38253 B10176.42;38261 B10176.63;38344 B10176.43;38273 B10176.78;38351 B10176.44;38390 B10176.64;38441 B10176.45;32337 B10176.73;38489 B10176.46;38500 B10176.65;38601 B10176.47;38518 B10176.74;38608 B10176.48;38656 B10176.66;38717 B10176.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-206737) 4194304, degreeTerms% "00638 1;00647 -1;01584 -1;01811 -1;02871 -1;03399 -1;03003 -1;03481 -1;03571 -1;03733 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00647 B10176.116;01584 B10176.117;01811 B10176.138;02871 B10176.142;03399 B10176.120;03003 B10176.143;03481 B10176.139;03571 B10176.144;03733 B10176.124"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-206737) 4194304, degreeTerms% "00638 1;00647 -1;01584 -1;01811 -1;02871 -1;03399 -1;03003 -1;03481 -1;03571 -1;03733 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3570389) 67108864, degreeTerms% "00638 1;00641 -1;02060 -1;02871 -2;03399 -1;03121 -1;03571 -2;03733 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00641 B10176.125;02060 B10176.130;02871 B10176.142;02871 B10176.145;03399 B10176.120;03121 B10176.128;03571 B10176.144;03571 B10176.146;03733 B10176.124"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00638 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4581) 65536, degreeTerms% "00638 1;00639 -1;02263 -1;03003 -2;03481 -1;03121 -1;03571 -2;03733 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00639 B10176.125;02263 B10176.126;03003 B10176.143;03003 B10176.147;03481 B10176.139;03121 B10176.128;03571 B10176.144;03571 B10176.146;03733 B10176.124"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1311729) 67108864, degreeTerms% "02050 1;02051 -1;08635 -1;09880 -2;11019 -1;12379 -1;12651 -2;13421 -1;12754 -1;13466 -2;13973 -1;12882 -1;13669 -2;14249 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02051 B10176.0;08635 B10176.82;12379 B10176.132;09880 B10176.84;12651 B10176.100;09880 B10176.86;12651 B10176.101;11019 B10176.88;13421 B10176.102;12754 B10176.9;12882 B10176.10;13466 B10176.11;13669 B10176.12;13466 B10176.13;13669 B10176.14;13973 B10176.15;14249 B10176.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-55601) 8388608, degreeTerms% "02050 1;02056 -1;05243 -1;09880 -1;07512 -1;11019 -1;06411 -1;12651 -1;08916 -1;13421 -1;08664 -1;13466 -1;12026 -1;13973 -1;09185 -1;13669 -1;12144 -1;14249 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02056 B10176.90;05243 B10176.91;06411 B10176.92;07512 B10176.93;08916 B10176.94;08664 B10176.3;09185 B10176.4;12026 B10176.7;12144 B10176.8;09880 B10176.84;12651 B10176.100;11019 B10176.88;13421 B10176.102;13466 B10176.11;13669 B10176.12;13973 B10176.15;14249 B10176.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-55601) 8388608, degreeTerms% "02050 1;02056 -1;05243 -1;09880 -1;07512 -1;11019 -1;06411 -1;12651 -1;08916 -1;13421 -1;08664 -1;13466 -1;12026 -1;13973 -1;09185 -1;13669 -1;12144 -1;14249 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (350267) 67108864, degreeTerms% "02050 1;02061 -1;04567 -1;12379 -1;06411 -2;12651 -2;08916 -1;13421 -1;06663 -1;12882 -1;09185 -2;13669 -2;12144 -1;14249 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02061 B10176.0;04567 B10176.137;06411 B10176.92;06411 B10176.96;08916 B10176.94;06663 B10176.2;09185 B10176.4;09185 B10176.6;12144 B10176.8;12379 B10176.132;12651 B10176.100;12651 B10176.101;13421 B10176.102;12882 B10176.10;13669 B10176.12;13669 B10176.14;14249 B10176.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02050 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (800077) 67108864, degreeTerms% "02050 1;02053 -1;05829 -1;12754 -1;08664 -2;13466 -2;12026 -1;13973 -1;06663 -1;12882 -1;09185 -2;13669 -2;12144 -1;14249 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02053 B10176.0;05829 B10176.1;06663 B10176.2;08664 B10176.3;09185 B10176.4;08664 B10176.5;09185 B10176.6;12026 B10176.7;12144 B10176.8;12754 B10176.9;12882 B10176.10;13466 B10176.11;13669 B10176.12;13466 B10176.13;13669 B10176.14;13973 B10176.15;14249 B10176.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1282103) 67108864, degreeTerms% "08630 1;08635 -1;17782 -1;19538 -2;20948 -1;22697 -1;26755 -2;30768 -1;22915 -1;27009 -2;31014 -1;30439 -1;36801 -2;37920 -1;32040 -1;32176 -2;33139 -1;38139 -1;38164 -2;38229 -1;38254 -1;38345 -2;38442 -1;38490 -1;38602 -2;38718 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08635 B10176.17;17782 B10176.18;19538 B10176.19;19538 B10176.20;20948 B10176.21;22697 B10176.22;26755 B10176.23;26755 B10176.24;30768 B10176.25;22915 B10176.26;27009 B10176.27;27009 B10176.28;31014 B10176.29;30439 B10176.30;36801 B10176.31;36801 B10176.32;37920 B10176.33;32040 B10176.34;32176 B10176.35;32176 B10176.36;33139 B10176.37;38139 B10176.97;38164 B10176.98;38164 B10176.99;38229 B10176.41;38254 B10176.141;38345 B10176.43;38345 B10176.44;38442 B10176.45;38490 B10176.46;38602 B10176.47;38602 B10176.48;38718 B10176.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-579741) 33554432, degreeTerms% "08630 1;08634 -1;18132 -1;19538 -1;20020 -1;20948 -1;24716 -1;26755 -1;28111 -1;30768 -1;26531 -1;27009 -1;30888 -1;31014 -1;34718 -1;36801 -1;37869 -1;37920 -1;27524 -1;32176 -1;29685 -1;33139 -1;32211 -1;38164 -1;37018 -1;38229 -1;38257 -1;38345 -1;38391 -1;38442 -1;38496 -1;38602 -1;38657 -1;38718 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08634 B10176.50;18132 B10176.51;19538 B10176.19;20020 B10176.52;20948 B10176.21;24716 B10176.53;26755 B10176.23;28111 B10176.54;30768 B10176.25;26531 B10176.55;27009 B10176.27;30888 B10176.56;31014 B10176.29;34718 B10176.57;36801 B10176.31;37869 B10176.58;37920 B10176.33;27524 B10176.59;32176 B10176.35;29685 B10176.104;33139 B10176.37;32211 B10176.61;38164 B10176.98;37018 B10176.62;38229 B10176.41;38257 B10176.63;38345 B10176.43;38391 B10176.64;38442 B10176.45;38496 B10176.65;38602 B10176.47;38657 B10176.66;38718 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-579741) 33554432, degreeTerms% "08630 1;08634 -1;18132 -1;19538 -1;20020 -1;20948 -1;24716 -1;26755 -1;28111 -1;30768 -1;26531 -1;27009 -1;30888 -1;31014 -1;34718 -1;36801 -1;37869 -1;37920 -1;27524 -1;32176 -1;29685 -1;33139 -1;32211 -1;38164 -1;37018 -1;38229 -1;38257 -1;38345 -1;38391 -1;38442 -1;38496 -1;38602 -1;38657 -1;38718 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-521805) 67108864, degreeTerms% "08630 1;08633 -1;21650 -1;22697 -1;24716 -2;26755 -2;28111 -1;30768 -1;25063 -1;30439 -1;34718 -2;36801 -2;37869 -1;37920 -1;23527 -1;38139 -1;32211 -2;38164 -2;37018 -1;38229 -1;32332 -1;38490 -1;38496 -2;38602 -2;38657 -1;38718 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08633 B10176.17;21650 B10176.67;22697 B10176.22;24716 B10176.53;26755 B10176.23;24716 B10176.68;26755 B10176.24;28111 B10176.54;30768 B10176.25;25063 B10176.69;30439 B10176.30;34718 B10176.57;36801 B10176.31;34718 B10176.70;36801 B10176.32;37869 B10176.58;37920 B10176.33;23527 B10176.71;38139 B10176.97;32211 B10176.61;38164 B10176.98;32211 B10176.72;38164 B10176.99;37018 B10176.62;38229 B10176.41;32332 B10176.73;38490 B10176.46;38496 B10176.65;38602 B10176.47;38496 B10176.74;38602 B10176.48;38657 B10176.66;38718 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-314759) 67108864, degreeTerms% "08630 1;08632 -1;21924 -1;22915 -1;26531 -2;27009 -2;30888 -1;31014 -1;25063 -1;30439 -1;34718 -2;36801 -2;37869 -1;37920 -1;31300 -1;38254 -1;38257 -2;38345 -2;38391 -1;38442 -1;32332 -1;38490 -1;38496 -2;38602 -2;38657 -1;38718 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08632 B10176.17;21924 B10176.75;22915 B10176.26;26531 B10176.55;27009 B10176.27;26531 B10176.76;27009 B10176.28;30888 B10176.56;31014 B10176.29;25063 B10176.69;30439 B10176.30;34718 B10176.57;36801 B10176.31;34718 B10176.70;36801 B10176.32;37869 B10176.58;37920 B10176.33;31300 B10176.77;38254 B10176.141;38257 B10176.63;38345 B10176.43;38257 B10176.78;38345 B10176.44;38391 B10176.64;38442 B10176.45;32332 B10176.73;38490 B10176.46;38496 B10176.65;38602 B10176.47;38496 B10176.74;38602 B10176.48;38657 B10176.66;38718 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08630 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1255035) 16777216, degreeTerms% "08630 1;08631 -1;22666 -1;32040 -1;27524 -2;32176 -2;29685 -1;33139 -1;23527 -1;38139 -1;32211 -2;38164 -2;37018 -1;38229 -1;31300 -1;38254 -1;38257 -2;38345 -2;38391 -1;38442 -1;32332 -1;38490 -1;38496 -2;38602 -2;38657 -1;38718 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08631 B10176.17;22666 B10176.79;32040 B10176.34;27524 B10176.59;32176 B10176.35;27524 B10176.80;32176 B10176.36;29685 B10176.104;33139 B10176.37;23527 B10176.71;38139 B10176.97;32211 B10176.61;38164 B10176.98;32211 B10176.72;38164 B10176.99;37018 B10176.62;38229 B10176.41;31300 B10176.77;38254 B10176.141;38257 B10176.63;38345 B10176.43;38257 B10176.78;38345 B10176.44;38391 B10176.64;38442 B10176.45;32332 B10176.73;38490 B10176.46;38496 B10176.65;38602 B10176.47;38496 B10176.74;38602 B10176.48;38657 B10176.66;38718 B10176.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows10320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-31037677) 67108864, degreeTerms% "00659 1;00665 -1;01605 -1;01822 -1;02913 -1;03428 -1;02961 -1;03423 -1;03592 -1;03747 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00665 B10176.125;01605 B10176.148;01822 B10176.138;02961 B10176.145;03423 B10176.120;02913 B10176.147;03428 B10176.149;03592 B10176.150;03747 B10176.124"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1950911) 33554432, degreeTerms% "00659 1;00667 -1;01602 -1;01822 -1;02968 -1;03428 -1;02906 -1;03423 -1;03588 -1;03747 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00667 B10176.151;01602 B10176.117;01822 B10176.138;02906 B10176.142;03423 B10176.120;02968 B10176.143;03428 B10176.149;03588 B10176.144;03747 B10176.124"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-15969201) 67108864, degreeTerms% "00659 1;00660 -1;02143 -1;02913 -1;02968 -1;03428 -1;03170 -1;03592 -1;03588 -1;03747 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00660 B10176.125;02143 B10176.152;02968 B10176.143;02913 B10176.147;03428 B10176.149;03170 B10176.128;03588 B10176.144;03592 B10176.150;03747 B10176.124"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00659 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1290765) 67108864, degreeTerms% "00659 1;00662 -1;02131 -1;02961 -1;02906 -1;03423 -1;03170 -1;03592 -1;03588 -1;03747 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00662 B10176.125;02131 B10176.130;02906 B10176.142;02961 B10176.145;03423 B10176.120;03170 B10176.128;03588 B10176.144;03592 B10176.150;03747 B10176.124"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1956129) 33554432, degreeTerms% "02129 1;02130 -1;08642 -1;09887 -1;09957 -1;11030 -1;12402 -1;12666 -1;12697 -1;13438 -1;12786 -1;13513 -1;13546 -1;14000 -1;12916 -1;13716 -1;13749 -1;14276 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02130 B10176.0;08642 B10176.82;12402 B10176.132;09887 B10176.84;12666 B10176.85;09957 B10176.86;12697 B10176.101;11030 B10176.88;13438 B10176.89;12786 B10176.9;12916 B10176.10;13513 B10176.11;13716 B10176.12;13546 B10176.13;13749 B10176.14;14000 B10176.15;14276 B10176.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-986415) 67108864, degreeTerms% "02129 1;02139 -1;05257 -1;09887 -1;07518 -1;11030 -1;06453 -1;12666 -1;08964 -1;13438 -1;08699 -1;13513 -1;12050 -1;14000 -1;09211 -1;13716 -1;12175 -1;14276 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02139 B10176.0;05257 B10176.91;06453 B10176.92;07518 B10176.93;08964 B10176.94;08699 B10176.3;09211 B10176.4;12050 B10176.7;12175 B10176.8;09887 B10176.84;12666 B10176.85;11030 B10176.88;13438 B10176.89;13513 B10176.11;13716 B10176.12;14000 B10176.15;14276 B10176.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3000305) 67108864, degreeTerms% "02129 1;02135 -1;05320 -1;09957 -1;07518 -1;11030 -1;06488 -1;12697 -1;08964 -1;13438 -1;08727 -1;13546 -1;12050 -1;14000 -1;09238 -1;13749 -1;12175 -1;14276 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02135 B10176.0;05320 B10176.103;06488 B10176.96;07518 B10176.93;08964 B10176.94;08727 B10176.5;09238 B10176.6;12050 B10176.7;12175 B10176.8;09957 B10176.86;12697 B10176.101;11030 B10176.88;13438 B10176.89;13546 B10176.13;13749 B10176.14;14000 B10176.15;14276 B10176.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1619379) 67108864, degreeTerms% "02129 1;02144 -1;04591 -1;12402 -1;06453 -1;12666 -1;06488 -1;12697 -1;08964 -1;13438 -1;06690 -1;12916 -1;09211 -1;13716 -1;09238 -1;13749 -1;12175 -1;14276 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02144 B10176.0;04591 B10176.137;06453 B10176.92;06488 B10176.96;08964 B10176.94;06690 B10176.2;09211 B10176.4;09238 B10176.6;12175 B10176.8;12402 B10176.132;12666 B10176.85;12697 B10176.101;13438 B10176.89;12916 B10176.10;13716 B10176.12;13749 B10176.14;14276 B10176.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02129 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1688549) 67108864, degreeTerms% "02129 1;02132 -1;05847 -1;12786 -1;08699 -1;13513 -1;08727 -1;13546 -1;12050 -1;14000 -1;06690 -1;12916 -1;09211 -1;13716 -1;09238 -1;13749 -1;12175 -1;14276 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02132 B10176.0;05847 B10176.1;06690 B10176.2;08699 B10176.3;09211 B10176.4;08727 B10176.5;09238 B10176.6;12050 B10176.7;12175 B10176.8;12786 B10176.9;12916 B10176.10;13513 B10176.11;13716 B10176.12;13546 B10176.13;13749 B10176.14;14000 B10176.15;14276 B10176.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-454047) 4194304, degreeTerms% "08636 1;08642 -1;17783 -1;19539 -1;19542 -1;20950 -1;22701 -1;26756 -1;26764 -1;30770 -1;22908 -1;27007 -1;27004 -1;31011 -1;30442 -1;36803 -1;36807 -1;37921 -1;32041 -1;32177 -1;32183 -1;33140 -1;38140 -1;38165 -1;38171 -1;38230 -1;38255 -1;38346 -1;38348 -1;38443 -1;38491 -1;38603 -1;38605 -1;38719 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08642 B10176.17;17783 B10176.18;19539 B10176.19;19542 B10176.20;20950 B10176.21;22701 B10176.22;26756 B10176.23;26764 B10176.24;30770 B10176.25;22908 B10176.153;27007 B10176.27;27004 B10176.28;31011 B10176.154;30442 B10176.30;36803 B10176.31;36807 B10176.32;37921 B10176.33;32041 B10176.34;32177 B10176.35;32183 B10176.36;33140 B10176.37;38140 B10176.97;38165 B10176.98;38171 B10176.99;38230 B10176.41;38255 B10176.155;38346 B10176.43;38348 B10176.44;38443 B10176.45;38491 B10176.46;38603 B10176.47;38605 B10176.48;38719 B10176.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1067869) 67108864, degreeTerms% "08636 1;08641 -1;18133 -1;19539 -1;20021 -1;20950 -1;24719 -1;26756 -1;28113 -1;30770 -1;26529 -1;27007 -1;30885 -1;31011 -1;34721 -1;36803 -1;37870 -1;37921 -1;27525 -1;32177 -1;29687 -1;33140 -1;32219 -1;38165 -1;37020 -1;38230 -1;38265 -1;38346 -1;38392 -1;38443 -1;38504 -1;38603 -1;38658 -1;38719 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08641 B10176.17;18133 B10176.51;19539 B10176.19;20021 B10176.52;20950 B10176.21;24719 B10176.53;26756 B10176.23;28113 B10176.54;30770 B10176.25;26529 B10176.55;27007 B10176.27;30885 B10176.156;31011 B10176.154;34721 B10176.57;36803 B10176.31;37870 B10176.58;37921 B10176.33;27525 B10176.59;32177 B10176.35;29687 B10176.104;33140 B10176.37;32219 B10176.61;38165 B10176.98;37020 B10176.62;38230 B10176.41;38265 B10176.63;38346 B10176.43;38392 B10176.64;38443 B10176.45;38504 B10176.65;38603 B10176.47;38658 B10176.66;38719 B10176.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1104135) 67108864, degreeTerms% "08636 1;08640 -1;18138 -1;19542 -1;20021 -1;20950 -1;24731 -1;26764 -1;28113 -1;30770 -1;26520 -1;27004 -1;30885 -1;31011 -1;34731 -1;36807 -1;37870 -1;37921 -1;27531 -1;32183 -1;29687 -1;33140 -1;32226 -1;38171 -1;37020 -1;38230 -1;38270 -1;38348 -1;38392 -1;38443 -1;38515 -1;38605 -1;38658 -1;38719 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08640 B10176.17;18138 B10176.105;19542 B10176.20;20021 B10176.52;20950 B10176.21;24731 B10176.68;26764 B10176.24;28113 B10176.54;30770 B10176.25;26520 B10176.76;27004 B10176.28;30885 B10176.156;31011 B10176.154;34731 B10176.70;36807 B10176.32;37870 B10176.58;37921 B10176.33;27531 B10176.80;32183 B10176.36;29687 B10176.104;33140 B10176.37;32226 B10176.72;38171 B10176.99;37020 B10176.62;38230 B10176.41;38270 B10176.78;38348 B10176.44;38392 B10176.64;38443 B10176.45;38515 B10176.74;38605 B10176.48;38658 B10176.66;38719 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (150973) 16777216, degreeTerms% "08636 1;08639 -1;21655 -1;22701 -1;24719 -1;26756 -1;24731 -1;26764 -1;28113 -1;30770 -1;25066 -1;30442 -1;34721 -1;36803 -1;34731 -1;36807 -1;37870 -1;37921 -1;23532 -1;38140 -1;32219 -1;38165 -1;32226 -1;38171 -1;37020 -1;38230 -1;32338 -1;38491 -1;38504 -1;38603 -1;38515 -1;38605 -1;38658 -1;38719 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08639 B10176.17;21655 B10176.67;22701 B10176.22;24719 B10176.53;26756 B10176.23;24731 B10176.68;26764 B10176.24;28113 B10176.54;30770 B10176.25;25066 B10176.69;30442 B10176.30;34721 B10176.57;36803 B10176.31;34731 B10176.70;36807 B10176.32;37870 B10176.58;37921 B10176.33;23532 B10176.71;38140 B10176.97;32219 B10176.61;38165 B10176.98;32226 B10176.72;38171 B10176.99;37020 B10176.62;38230 B10176.41;32338 B10176.73;38491 B10176.46;38504 B10176.65;38603 B10176.47;38515 B10176.74;38605 B10176.48;38658 B10176.66;38719 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-10614021) 67108864, degreeTerms% "08636 1;08638 -1;21909 -1;22908 -1;26529 -1;27007 -1;26520 -1;27004 -1;30885 -1;31011 -1;25066 -1;30442 -1;34721 -1;36803 -1;34731 -1;36807 -1;37870 -1;37921 -1;31303 -1;38255 -1;38265 -1;38346 -1;38270 -1;38348 -1;38392 -1;38443 -1;32338 -1;38491 -1;38504 -1;38603 -1;38515 -1;38605 -1;38658 -1;38719 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08638 B10176.17;21909 B10176.157;22908 B10176.153;26529 B10176.55;27007 B10176.27;26520 B10176.76;27004 B10176.28;30885 B10176.156;31011 B10176.154;25066 B10176.69;30442 B10176.30;34721 B10176.57;36803 B10176.31;34731 B10176.70;36807 B10176.32;37870 B10176.58;37921 B10176.33;31303 B10176.77;38255 B10176.155;38265 B10176.63;38346 B10176.43;38270 B10176.78;38348 B10176.44;38392 B10176.64;38443 B10176.45;32338 B10176.73;38491 B10176.46;38504 B10176.65;38603 B10176.47;38515 B10176.74;38605 B10176.48;38658 B10176.66;38719 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08636 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1729775) 16777216, degreeTerms% "08636 1;08637 -1;22670 -1;32041 -1;27525 -1;32177 -1;27531 -1;32183 -1;29687 -1;33140 -1;23532 -1;38140 -1;32219 -1;38165 -1;32226 -1;38171 -1;37020 -1;38230 -1;31303 -1;38255 -1;38265 -1;38346 -1;38270 -1;38348 -1;38392 -1;38443 -1;32338 -1;38491 -1;38504 -1;38603 -1;38515 -1;38605 -1;38658 -1;38719 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08637 B10176.17;22670 B10176.79;32041 B10176.34;27525 B10176.59;32177 B10176.35;27531 B10176.80;32183 B10176.36;29687 B10176.104;33140 B10176.37;23532 B10176.71;38140 B10176.97;32219 B10176.61;38165 B10176.98;32226 B10176.72;38171 B10176.99;37020 B10176.62;38230 B10176.41;31303 B10176.77;38255 B10176.155;38265 B10176.63;38346 B10176.43;38270 B10176.78;38348 B10176.44;38392 B10176.64;38443 B10176.45;32338 B10176.73;38491 B10176.46;38504 B10176.65;38603 B10176.47;38515 B10176.74;38605 B10176.48;38658 B10176.66;38719 B10176.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-64329) 33554432, degreeTerms% "00576 1;00596 -1;01523 -1;01776 -1;02934 -1;03467 -1;02788 -1;03336 -1;03524 -1;03703 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00596 B10176.125;01523 B10176.117;01776 B10176.118;02788 B10176.142;03336 B10176.120;02934 B10176.143;03467 B10176.122;03524 B10176.144;03703 B10176.124"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows10336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2060803) 67108864, degreeTerms% "00576 1;00586 -1;01660 -1;01776 -1;03061 -1;03467 -1;03022 -1;03336 -1;03604 -1;03703 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00586 B10176.125;01660 B10176.140;01776 B10176.118;03022 B10176.131;03336 B10176.120;03061 B10176.127;03467 B10176.122;03604 B10176.129;03703 B10176.124"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-804511) 8388608, degreeTerms% "00576 1;00577 -1;02254 -1;02934 -1;03061 -1;03467 -1;03099 -1;03524 -1;03604 -1;03703 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00577 B10176.125;02254 B10176.126;02934 B10176.143;03061 B10176.127;03467 B10176.122;03099 B10176.128;03524 B10176.144;03604 B10176.129;03703 B10176.124"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00576 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3561735) 67108864, degreeTerms% "00576 1;00580 -1;02031 -1;02788 -1;03022 -1;03336 -1;03099 -1;03524 -1;03604 -1;03703 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00580 B10176.125;02031 B10176.130;02788 B10176.142;03022 B10176.131;03336 B10176.120;03099 B10176.128;03524 B10176.144;03604 B10176.129;03703 B10176.124"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-330457) 33554432, degreeTerms% "02240 1;02241 -1;08649 -1;09950 -1;10013 -1;11050 -1;12435 -1;12712 -1;12737 -1;13445 -1;12751 -1;13600 -1;13619 -1;14039 -1;13005 -1;13803 -1;13822 -1;14315 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02241 B10176.0;08649 B10176.82;12435 B10176.132;09950 B10176.84;12712 B10176.85;10013 B10176.86;12737 B10176.87;11050 B10176.88;13445 B10176.89;12751 B10176.106;13005 B10176.10;13600 B10176.11;13803 B10176.12;13619 B10176.13;13822 B10176.14;14039 B10176.15;14315 B10176.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (127121) 67108864, degreeTerms% "02240 1;02250 -1;05306 -1;09950 -1;07531 -1;11050 -1;06614 -1;12712 -1;09076 -1;13445 -1;08804 -1;13600 -1;12102 -1;14039 -1;09299 -1;13803 -1;12224 -1;14315 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02250 B10176.0;05306 B10176.91;06614 B10176.92;07531 B10176.93;09076 B10176.94;08804 B10176.3;09299 B10176.4;12102 B10176.7;12224 B10176.8;09950 B10176.84;12712 B10176.85;11050 B10176.88;13445 B10176.89;13600 B10176.11;13803 B10176.12;14039 B10176.15;14315 B10176.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-487799) 33554432, degreeTerms% "02240 1;02246 -1;05404 -1;10013 -1;07531 -1;11050 -1;06649 -1;12737 -1;09076 -1;13445 -1;08888 -1;13619 -1;12102 -1;14039 -1;09346 -1;13822 -1;12224 -1;14315 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02246 B10176.0;05404 B10176.103;06649 B10176.96;07531 B10176.93;09076 B10176.94;08888 B10176.5;09346 B10176.6;12102 B10176.7;12224 B10176.8;10013 B10176.86;12737 B10176.87;11050 B10176.88;13445 B10176.89;13619 B10176.13;13822 B10176.14;14039 B10176.15;14315 B10176.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2027877) 67108864, degreeTerms% "02240 1;02255 -1;04632 -1;12435 -1;06614 -1;12712 -1;06649 -1;12737 -1;09076 -1;13445 -1;06767 -1;13005 -1;09299 -1;13803 -1;09346 -1;13822 -1;12224 -1;14315 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02255 B10176.0;04632 B10176.137;06614 B10176.92;06649 B10176.96;09076 B10176.94;06767 B10176.2;09299 B10176.4;09346 B10176.6;12224 B10176.8;12435 B10176.132;12712 B10176.85;12737 B10176.87;13445 B10176.89;13005 B10176.10;13803 B10176.12;13822 B10176.14;14315 B10176.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02240 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (929777) 67108864, degreeTerms% "02240 1;02243 -1;05823 -1;12751 -1;08804 -1;13600 -1;08888 -1;13619 -1;12102 -1;14039 -1;06767 -1;13005 -1;09299 -1;13803 -1;09346 -1;13822 -1;12224 -1;14315 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02243 B10176.0;05823 B10176.107;06767 B10176.2;08804 B10176.3;09299 B10176.4;08888 B10176.5;09346 B10176.6;12102 B10176.7;12224 B10176.8;12751 B10176.106;13005 B10176.10;13600 B10176.11;13803 B10176.12;13619 B10176.13;13822 B10176.14;14039 B10176.15;14315 B10176.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1854481) 67108864, degreeTerms% "08643 1;08649 -1;17784 -1;19540 -1;19549 -1;20951 -1;22707 -1;26763 -1;26770 -1;30772 -1;22903 -1;26998 -1;27010 -1;31008 -1;30449 -1;36804 -1;36816 -1;37922 -1;32045 -1;32182 -1;32195 -1;33145 -1;38143 -1;38170 -1;38180 -1;38231 -1;38252 -1;38347 -1;38352 -1;38444 -1;38492 -1;38604 -1;38609 -1;38720 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08649 B10176.17;17784 B10176.18;19540 B10176.19;19549 B10176.20;20951 B10176.21;22707 B10176.22;26763 B10176.23;26770 B10176.24;30772 B10176.25;22903 B10176.26;26998 B10176.27;27010 B10176.109;31008 B10176.29;30449 B10176.30;36804 B10176.31;36816 B10176.32;37922 B10176.33;32045 B10176.34;32182 B10176.35;32195 B10176.36;33145 B10176.37;38143 B10176.97;38170 B10176.98;38180 B10176.99;38231 B10176.41;38252 B10176.42;38347 B10176.43;38352 B10176.44;38444 B10176.45;38492 B10176.46;38604 B10176.47;38609 B10176.48;38720 B10176.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (3049507) 67108864, degreeTerms% "08643 1;08648 -1;18134 -1;19540 -1;20024 -1;20951 -1;24728 -1;26763 -1;28124 -1;30772 -1;26514 -1;26998 -1;30880 -1;31008 -1;34737 -1;36804 -1;37871 -1;37922 -1;27527 -1;32182 -1;29691 -1;33145 -1;32259 -1;38170 -1;37025 -1;38231 -1;38283 -1;38347 -1;38393 -1;38444 -1;38528 -1;38604 -1;38659 -1;38720 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08648 B10176.17;18134 B10176.51;19540 B10176.19;20024 B10176.52;20951 B10176.21;24728 B10176.53;26763 B10176.23;28124 B10176.54;30772 B10176.25;26514 B10176.55;26998 B10176.27;30880 B10176.56;31008 B10176.29;34737 B10176.57;36804 B10176.31;37871 B10176.58;37922 B10176.33;27527 B10176.59;32182 B10176.35;29691 B10176.60;33145 B10176.37;32259 B10176.61;38170 B10176.98;37025 B10176.62;38231 B10176.41;38283 B10176.63;38347 B10176.43;38393 B10176.64;38444 B10176.45;38528 B10176.65;38604 B10176.47;38659 B10176.66;38720 B10176.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (124809) 67108864, degreeTerms% "08643 1;08647 -1;18154 -1;19549 -1;20024 -1;20951 -1;24755 -1;26770 -1;28124 -1;30772 -1;26536 -1;27010 -1;30880 -1;31008 -1;34746 -1;36816 -1;37871 -1;37922 -1;27552 -1;32195 -1;29691 -1;33145 -1;32264 -1;38180 -1;37025 -1;38231 -1;38286 -1;38352 -1;38393 -1;38444 -1;38531 -1;38609 -1;38659 -1;38720 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08647 B10176.17;18154 B10176.105;19549 B10176.20;20024 B10176.52;20951 B10176.21;24755 B10176.68;26770 B10176.24;28124 B10176.54;30772 B10176.25;26536 B10176.76;27010 B10176.109;30880 B10176.56;31008 B10176.29;34746 B10176.70;36816 B10176.32;37871 B10176.58;37922 B10176.33;27552 B10176.80;32195 B10176.36;29691 B10176.60;33145 B10176.37;32264 B10176.72;38180 B10176.99;37025 B10176.62;38231 B10176.41;38286 B10176.113;38352 B10176.44;38393 B10176.64;38444 B10176.45;38531 B10176.112;38609 B10176.48;38659 B10176.66;38720 B10176.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4991699) 67108864, degreeTerms% "08643 1;08646 -1;21665 -1;22707 -1;24728 -1;26763 -1;24755 -1;26770 -1;28124 -1;30772 -1;25075 -1;30449 -1;34737 -1;36804 -1;34746 -1;36816 -1;37871 -1;37922 -1;23545 -1;38143 -1;32259 -1;38170 -1;32264 -1;38180 -1;37025 -1;38231 -1;32363 -1;38492 -1;38528 -1;38604 -1;38531 -1;38609 -1;38659 -1;38720 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08646 B10176.17;21665 B10176.67;22707 B10176.22;24728 B10176.53;26763 B10176.23;24755 B10176.68;26770 B10176.24;28124 B10176.54;30772 B10176.25;25075 B10176.69;30449 B10176.30;34737 B10176.57;36804 B10176.31;34746 B10176.70;36816 B10176.32;37871 B10176.58;37922 B10176.33;23545 B10176.71;38143 B10176.97;32259 B10176.61;38170 B10176.98;32264 B10176.72;38180 B10176.99;37025 B10176.62;38231 B10176.41;32363 B10176.73;38492 B10176.46;38528 B10176.65;38604 B10176.47;38531 B10176.112;38609 B10176.48;38659 B10176.66;38720 B10176.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3771795) 67108864, degreeTerms% "08643 1;08645 -1;21903 -1;22903 -1;26514 -1;26998 -1;26536 -1;27010 -1;30880 -1;31008 -1;25075 -1;30449 -1;34737 -1;36804 -1;34746 -1;36816 -1;37871 -1;37922 -1;31299 -1;38252 -1;38283 -1;38347 -1;38286 -1;38352 -1;38393 -1;38444 -1;32363 -1;38492 -1;38528 -1;38604 -1;38531 -1;38609 -1;38659 -1;38720 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08645 B10176.17;21903 B10176.75;22903 B10176.26;26514 B10176.55;26998 B10176.27;26536 B10176.76;27010 B10176.109;30880 B10176.56;31008 B10176.29;25075 B10176.69;30449 B10176.30;34737 B10176.57;36804 B10176.31;34746 B10176.70;36816 B10176.32;37871 B10176.58;37922 B10176.33;31299 B10176.81;38252 B10176.42;38283 B10176.63;38347 B10176.43;38286 B10176.113;38352 B10176.44;38393 B10176.64;38444 B10176.45;32363 B10176.73;38492 B10176.46;38528 B10176.65;38604 B10176.47;38531 B10176.112;38609 B10176.48;38659 B10176.66;38720 B10176.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08643 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-107581) 2097152, degreeTerms% "08643 1;08644 -1;22676 -1;32045 -1;27527 -1;32182 -1;27552 -1;32195 -1;29691 -1;33145 -1;23545 -1;38143 -1;32259 -1;38170 -1;32264 -1;38180 -1;37025 -1;38231 -1;31299 -1;38252 -1;38283 -1;38347 -1;38286 -1;38352 -1;38393 -1;38444 -1;32363 -1;38492 -1;38528 -1;38604 -1;38531 -1;38609 -1;38659 -1;38720 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08644 B10176.17;22676 B10176.79;32045 B10176.34;27527 B10176.59;32182 B10176.35;27552 B10176.80;32195 B10176.36;29691 B10176.60;33145 B10176.37;23545 B10176.71;38143 B10176.97;32259 B10176.61;38170 B10176.98;32264 B10176.72;38180 B10176.99;37025 B10176.62;38231 B10176.41;31299 B10176.81;38252 B10176.42;38283 B10176.63;38347 B10176.43;38286 B10176.113;38352 B10176.44;38393 B10176.64;38444 B10176.45;32363 B10176.73;38492 B10176.46;38528 B10176.65;38604 B10176.47;38531 B10176.112;38609 B10176.48;38659 B10176.66;38720 B10176.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00635 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-989543) 67108864, degreeTerms% "00635 1;00645 -1;01581 -1;01808 -1;03010 -1;03483 -1;02864 -1;03394 -1;03567 -1;03731 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00645 B10176.116;01581 B10176.117;01808 B10176.118;02864 B10176.142;03394 B10176.120;03010 B10176.143;03483 B10176.122;03567 B10176.144;03731 B10176.124"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-989543) 67108864, degreeTerms% "00635 1;00645 -1;01581 -1;01808 -1;03010 -1;03483 -1;02864 -1;03394 -1;03567 -1;03731 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows10352
end
end
