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
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780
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
