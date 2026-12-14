module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11328
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P025
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import ENReplay.Keys.P026
public import ENReplay.Keys.P050

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11392

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-193213) 33554432, degreeTerms% "09338 1;09340 -1;22566 -1;23064 -1;26705 -1;27183 -1;26883 -1;27229 -1;31081 -1;31236 -1;28934 -1;30619 -1;35647 -1;36950 -1;36894 -1;36980 -1;38058 -1;38103 -1;38515 -1;38605 -1;39340 -1;39431 -1;39507 -1;39598 -1;40090 -1;40195 -1;40408 -1;40463 -1;40581 -1;40622 -1;40655 -1;40692 -1;40755 -1;40831 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09340 B11328.33;22566 B11328.113;23064 B11328.42;26705 B11328.70;27183 B11328.43;26883 B11328.84;27229 B11328.117;31081 B11328.71;31236 B11328.45;28934 B11328.91;30619 B11328.46;35647 B11328.72;36950 B11328.47;36894 B11328.125;36980 B11328.121;38058 B11328.73;38103 B11328.49;38515 B11328.95;38605 B11328.58;39340 B11328.78;39431 B11328.59;39507 B11328.88;39598 B11328.60;40090 B11328.79;40195 B11328.61;40408 B11328.93;40463 B11328.62;40581 B11328.80;40622 B11328.63;40655 B11328.127;40692 B11328.123;40755 B11328.81;40831 B11328.65"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3408807) 67108864, degreeTerms% "09338 1;09339 -1;34744 -1;34828 -1;34988 -1;35337 -1;35213 -1;35388 -1;35951 -1;36085 -1;38504 -1;38603 -1;39338 -1;39429 -1;39509 -1;39600 -1;40088 -1;40193 -1;38515 -1;38605 -1;39340 -1;39431 -1;39507 -1;39598 -1;40090 -1;40195 -1;40408 -1;40463 -1;40581 -1;40622 -1;40655 -1;40692 -1;40755 -1;40831 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09339 B11328.33;34744 B11328.96;34828 B11328.50;34988 B11328.74;35337 B11328.51;35213 B11328.126;35388 B11328.122;35951 B11328.75;36085 B11328.53;38504 B11328.92;38603 B11328.54;39338 B11328.76;39429 B11328.55;39509 B11328.87;39600 B11328.56;40088 B11328.77;40193 B11328.57;38515 B11328.95;38605 B11328.58;39340 B11328.78;39431 B11328.59;39507 B11328.88;39598 B11328.60;40090 B11328.79;40195 B11328.61;40408 B11328.93;40463 B11328.62;40581 B11328.80;40622 B11328.63;40655 B11328.127;40692 B11328.123;40755 B11328.81;40831 B11328.65"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03604 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-701933) 33554432, degreeTerms% "03604 1;03605 -1;09351 -1;11473 -1;11530 -1;11885 -1;13727 -1;15073 -1;15131 -1;15636 -1;13825 -1;15124 -1;15202 -1;15680 -1;15201 -1;15679 -1;15800 -1;15876 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03605 B11328.0;09351 B11328.1;11473 B11328.2;13727 B11328.3;15073 B11328.4;13825 B11328.5;15124 B11328.6;15201 B11328.128;15679 B11328.8;11530 B11328.9;11885 B11328.10;15131 B11328.104;15636 B11328.12;15202 B11328.100;15680 B11328.14;15800 B11328.102;15876 B11328.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03604 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-626121) 67108864, degreeTerms% "03604 1;03613 -1;08525 -1;11473 -1;11425 -1;11885 -1;11423 -1;15073 -1;15047 -1;15636 -1;11470 -1;15124 -1;15072 -1;15680 -1;11883 -1;15679 -1;15633 -1;15876 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03613 B11328.0;08525 B11328.17;11423 B11328.18;11470 B11328.19;11883 B11328.20;11425 B11328.21;15047 B11328.22;15072 B11328.23;15633 B11328.24;11473 B11328.2;15073 B11328.4;15124 B11328.6;15679 B11328.8;11885 B11328.10;15636 B11328.12;15680 B11328.14;15876 B11328.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03604 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-421081) 33554432, degreeTerms% "03604 1;03607 -1;09221 -1;11530 -1;11425 -1;11885 -1;13625 -1;15131 -1;15047 -1;15636 -1;13725 -1;15202 -1;15072 -1;15680 -1;15128 -1;15800 -1;15633 -1;15876 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03607 B11328.0;09221 B11328.25;11425 B11328.21;13625 B11328.26;15047 B11328.22;13725 B11328.27;15072 B11328.23;15128 B11328.129;15633 B11328.24;11530 B11328.9;11885 B11328.10;15131 B11328.104;15636 B11328.12;15202 B11328.100;15680 B11328.14;15800 B11328.102;15876 B11328.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03604 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-37867) 8388608, degreeTerms% "03604 1;03610 -1;09219 -1;13727 -1;11423 -1;15073 -1;13625 -1;15131 -1;15047 -1;15636 -1;11527 -1;15201 -1;11883 -1;15679 -1;15128 -1;15800 -1;15633 -1;15876 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03610 B11328.29;09219 B11328.30;11423 B11328.18;11527 B11328.31;11883 B11328.20;13625 B11328.26;15047 B11328.22;15128 B11328.129;15633 B11328.24;13727 B11328.3;15073 B11328.4;15201 B11328.128;15679 B11328.8;15131 B11328.104;15636 B11328.12;15800 B11328.102;15876 B11328.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03604 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-453687) 67108864, degreeTerms% "03604 1;03609 -1;09347 -1;13825 -1;11470 -1;15124 -1;13725 -1;15202 -1;15072 -1;15680 -1;11527 -1;15201 -1;11883 -1;15679 -1;15128 -1;15800 -1;15633 -1;15876 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03609 B11328.0;09347 B11328.32;11470 B11328.19;11527 B11328.31;11883 B11328.20;13725 B11328.27;15072 B11328.23;15128 B11328.129;15633 B11328.24;13825 B11328.5;15124 B11328.6;15201 B11328.128;15679 B11328.8;15202 B11328.100;15680 B11328.14;15800 B11328.102;15876 B11328.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2292373) 67108864, degreeTerms% "09345 1;09351 -1;17893 -1;19800 -1;19835 -1;21066 -1;23061 -1;27190 -1;27223 -1;31239 -1;23075 -1;27195 -1;27230 -1;31243 -1;30622 -1;36962 -1;36976 -1;38104 -1;34830 -1;35339 -1;35385 -1;36090 -1;38607 -1;39433 -1;39595 -1;40197 -1;38609 -1;39435 -1;39599 -1;40199 -1;40464 -1;40623 -1;40689 -1;40832 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09351 B11328.33;17893 B11328.34;19800 B11328.35;19835 B11328.36;21066 B11328.37;23061 B11328.38;27190 B11328.39;27223 B11328.116;31239 B11328.41;23075 B11328.42;27195 B11328.43;27230 B11328.117;31243 B11328.45;30622 B11328.46;36962 B11328.47;36976 B11328.105;38104 B11328.49;34830 B11328.50;35339 B11328.51;35385 B11328.52;36090 B11328.53;38607 B11328.54;39433 B11328.55;39595 B11328.56;40197 B11328.57;38609 B11328.58;39435 B11328.59;39599 B11328.60;40199 B11328.61;40464 B11328.62;40623 B11328.63;40689 B11328.106;40832 B11328.65"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-179443) 16777216, degreeTerms% "09345 1;09350 -1;18918 -1;19800 -1;20991 -1;21066 -1;26712 -1;27190 -1;31085 -1;31239 -1;26717 -1;27195 -1;31092 -1;31243 -1;35665 -1;36962 -1;38061 -1;38104 -1;34999 -1;35339 -1;35956 -1;36090 -1;39342 -1;39433 -1;40092 -1;40197 -1;39344 -1;39435 -1;40094 -1;40199 -1;40582 -1;40623 -1;40756 -1;40832 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09350 B11328.33;18918 B11328.66;19800 B11328.35;20991 B11328.67;21066 B11328.37;26712 B11328.68;27190 B11328.39;31085 B11328.69;31239 B11328.41;26717 B11328.70;27195 B11328.43;31092 B11328.71;31243 B11328.45;35665 B11328.72;36962 B11328.47;38061 B11328.73;38104 B11328.49;34999 B11328.74;35339 B11328.51;35956 B11328.75;36090 B11328.53;39342 B11328.76;39433 B11328.55;40092 B11328.77;40197 B11328.57;39344 B11328.78;39435 B11328.59;40094 B11328.79;40199 B11328.61;40582 B11328.80;40623 B11328.63;40756 B11328.81;40832 B11328.65"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1047657) 33554432, degreeTerms% "09345 1;09349 -1;19342 -1;19835 -1;20991 -1;21066 -1;26877 -1;27223 -1;31085 -1;31239 -1;26890 -1;27230 -1;31092 -1;31243 -1;36888 -1;36976 -1;38061 -1;38104 -1;35208 -1;35385 -1;35956 -1;36090 -1;39504 -1;39595 -1;40092 -1;40197 -1;39508 -1;39599 -1;40094 -1;40199 -1;40652 -1;40689 -1;40756 -1;40832 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09349 B11328.33;19342 B11328.82;19835 B11328.36;20991 B11328.67;21066 B11328.37;26877 B11328.83;27223 B11328.116;31085 B11328.69;31239 B11328.41;26890 B11328.84;27230 B11328.117;31092 B11328.71;31243 B11328.45;36888 B11328.85;36976 B11328.105;38061 B11328.73;38104 B11328.49;35208 B11328.86;35385 B11328.52;35956 B11328.75;36090 B11328.53;39504 B11328.87;39595 B11328.56;40092 B11328.77;40197 B11328.57;39508 B11328.88;39599 B11328.60;40094 B11328.79;40199 B11328.61;40652 B11328.107;40689 B11328.106;40756 B11328.81;40832 B11328.65"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1121703) 67108864, degreeTerms% "09345 1;09348 -1;22562 -1;23061 -1;26712 -1;27190 -1;26877 -1;27223 -1;31085 -1;31239 -1;28939 -1;30622 -1;35665 -1;36962 -1;36888 -1;36976 -1;38061 -1;38104 -1;38511 -1;38607 -1;39342 -1;39433 -1;39504 -1;39595 -1;40092 -1;40197 -1;40409 -1;40464 -1;40582 -1;40623 -1;40652 -1;40689 -1;40756 -1;40832 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09348 B11328.33;22562 B11328.90;23061 B11328.38;26712 B11328.68;27190 B11328.39;26877 B11328.83;27223 B11328.116;31085 B11328.69;31239 B11328.41;28939 B11328.91;30622 B11328.46;35665 B11328.72;36962 B11328.47;36888 B11328.85;36976 B11328.105;38061 B11328.73;38104 B11328.49;38511 B11328.92;38607 B11328.54;39342 B11328.76;39433 B11328.55;39504 B11328.87;39595 B11328.56;40092 B11328.77;40197 B11328.57;40409 B11328.93;40464 B11328.62;40582 B11328.80;40623 B11328.63;40652 B11328.107;40689 B11328.106;40756 B11328.81;40832 B11328.65"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-202089) 16777216, degreeTerms% "09345 1;09347 -1;22577 -1;23075 -1;26717 -1;27195 -1;26890 -1;27230 -1;31092 -1;31243 -1;28939 -1;30622 -1;35665 -1;36962 -1;36888 -1;36976 -1;38061 -1;38104 -1;38531 -1;38609 -1;39344 -1;39435 -1;39508 -1;39599 -1;40094 -1;40199 -1;40409 -1;40464 -1;40582 -1;40623 -1;40652 -1;40689 -1;40756 -1;40832 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09347 B11328.33;22577 B11328.94;23075 B11328.42;26717 B11328.70;27195 B11328.43;26890 B11328.84;27230 B11328.117;31092 B11328.71;31243 B11328.45;28939 B11328.91;30622 B11328.46;35665 B11328.72;36962 B11328.47;36888 B11328.85;36976 B11328.105;38061 B11328.73;38104 B11328.49;38531 B11328.95;38609 B11328.58;39344 B11328.78;39435 B11328.59;39508 B11328.88;39599 B11328.60;40094 B11328.79;40199 B11328.61;40409 B11328.93;40464 B11328.62;40582 B11328.80;40623 B11328.63;40652 B11328.107;40689 B11328.106;40756 B11328.81;40832 B11328.65"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09345 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1099941) 33554432, degreeTerms% "09345 1;09346 -1;34746 -1;34830 -1;34999 -1;35339 -1;35208 -1;35385 -1;35956 -1;36090 -1;38511 -1;38607 -1;39342 -1;39433 -1;39504 -1;39595 -1;40092 -1;40197 -1;38531 -1;38609 -1;39344 -1;39435 -1;39508 -1;39599 -1;40094 -1;40199 -1;40409 -1;40464 -1;40582 -1;40623 -1;40652 -1;40689 -1;40756 -1;40832 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09346 B11328.33;34746 B11328.96;34830 B11328.50;34999 B11328.74;35339 B11328.51;35208 B11328.86;35385 B11328.52;35956 B11328.75;36090 B11328.53;38511 B11328.92;38607 B11328.54;39342 B11328.76;39433 B11328.55;39504 B11328.87;39595 B11328.56;40092 B11328.77;40197 B11328.57;38531 B11328.95;38609 B11328.58;39344 B11328.78;39435 B11328.59;39508 B11328.88;39599 B11328.60;40094 B11328.79;40199 B11328.61;40409 B11328.93;40464 B11328.62;40582 B11328.80;40623 B11328.63;40652 B11328.107;40689 B11328.106;40756 B11328.81;40832 B11328.65"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03620 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-576111) 67108864, degreeTerms% "03620 1;03622 -1;09357 -1;11479 -1;11536 -1;11891 -1;13767 -2;15099 -2;15143 -2;15649 -2;15213 -1;15685 -1;15805 -1;15881 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03622 B11328.0;09357 B11328.32;11479 B11328.19;11536 B11328.31;11891 B11328.97;13767 B11328.27;15099 B11328.23;15143 B11328.129;15649 B11328.24;13767 B11328.130;15099 B11328.131;15143 B11328.128;15649 B11328.99;15213 B11328.100;15685 B11328.101;15805 B11328.102;15881 B11328.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03620 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2059289) 67108864, degreeTerms% "03620 1;03629 -1;08531 -1;11479 -1;11431 -1;11891 -1;11443 -2;15099 -2;15053 -2;15649 -2;11895 -1;15685 -1;15653 -1;15881 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03629 B11328.0;08531 B11328.17;11431 B11328.18;11479 B11328.19;11891 B11328.97;11443 B11328.21;15053 B11328.22;15099 B11328.23;15649 B11328.24;11443 B11328.2;15053 B11328.4;15099 B11328.131;15649 B11328.99;11895 B11328.103;15653 B11328.12;15685 B11328.101;15881 B11328.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03620 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1158795) 67108864, degreeTerms% "03620 1;03625 -1;09227 -1;11536 -1;11431 -1;11891 -1;13638 -2;15143 -2;15053 -2;15649 -2;15154 -1;15805 -1;15653 -1;15881 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03625 B11328.0;09227 B11328.30;11431 B11328.18;11536 B11328.31;11891 B11328.97;13638 B11328.26;15053 B11328.22;15143 B11328.129;15649 B11328.24;13638 B11328.3;15053 B11328.4;15143 B11328.128;15649 B11328.99;15154 B11328.104;15653 B11328.12;15805 B11328.102;15881 B11328.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03620 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-122565) 16777216, degreeTerms% "03620 1;03621 -1;09260 -1;13767 -1;11443 -1;15099 -1;13638 -1;15143 -1;15053 -1;15649 -1;11547 -1;15213 -1;11895 -1;15685 -1;15154 -1;15805 -1;15653 -1;15881 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03621 B11328.132;09260 B11328.25;11443 B11328.21;13638 B11328.26;15053 B11328.22;13767 B11328.27;15099 B11328.23;15143 B11328.129;15649 B11328.24;11547 B11328.9;11895 B11328.103;15154 B11328.104;15653 B11328.12;15213 B11328.100;15685 B11328.101;15805 B11328.102;15881 B11328.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-122565) 16777216, degreeTerms% "03620 1;03621 -1;09260 -1;13767 -1;11443 -1;15099 -1;13638 -1;15143 -1;15053 -1;15649 -1;11547 -1;15213 -1;11895 -1;15685 -1;15154 -1;15805 -1;15653 -1;15881 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09352 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2698877) 67108864, degreeTerms% "09352 1;09357 -1;17894 -1;19801 -1;19836 -1;21067 -1;23065 -2;27192 -2;27225 -2;31241 -2;30624 -1;36963 -1;36977 -1;38105 -1;34831 -1;35340 -1;35386 -1;36091 -1;38608 -2;39434 -2;39596 -2;40198 -2;40465 -1;40624 -1;40690 -1;40833 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09357 B11328.33;17894 B11328.34;19801 B11328.35;19836 B11328.36;21067 B11328.37;23065 B11328.38;27192 B11328.39;27225 B11328.116;31241 B11328.41;23065 B11328.42;27192 B11328.43;27225 B11328.117;31241 B11328.45;30624 B11328.46;36963 B11328.47;36977 B11328.105;38105 B11328.49;34831 B11328.50;35340 B11328.51;35386 B11328.52;36091 B11328.53;38608 B11328.54;39434 B11328.55;39596 B11328.56;40198 B11328.57;38608 B11328.58;39434 B11328.59;39596 B11328.60;40198 B11328.61;40465 B11328.62;40624 B11328.63;40690 B11328.106;40833 B11328.65"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09352 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3582691) 67108864, degreeTerms% "09352 1;09356 -1;18919 -1;19801 -1;20992 -1;21067 -1;26714 -2;27192 -2;31087 -2;31241 -2;35667 -1;36963 -1;38062 -1;38105 -1;35000 -1;35340 -1;35957 -1;36091 -1;39343 -2;39434 -2;40093 -2;40198 -2;40583 -1;40624 -1;40757 -1;40833 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09356 B11328.33;18919 B11328.66;19801 B11328.35;20992 B11328.67;21067 B11328.37;26714 B11328.68;27192 B11328.39;31087 B11328.69;31241 B11328.41;26714 B11328.70;27192 B11328.43;31087 B11328.71;31241 B11328.45;35667 B11328.72;36963 B11328.47;38062 B11328.73;38105 B11328.49;35000 B11328.74;35340 B11328.51;35957 B11328.75;36091 B11328.53;39343 B11328.76;39434 B11328.55;40093 B11328.77;40198 B11328.57;39343 B11328.78;39434 B11328.59;40093 B11328.79;40198 B11328.61;40583 B11328.80;40624 B11328.63;40757 B11328.81;40833 B11328.65"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09352 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3132489) 67108864, degreeTerms% "09352 1;09355 -1;19343 -1;19836 -1;20992 -1;21067 -1;26879 -2;27225 -2;31087 -2;31241 -2;36889 -1;36977 -1;38062 -1;38105 -1;35209 -1;35386 -1;35957 -1;36091 -1;39505 -2;39596 -2;40093 -2;40198 -2;40653 -1;40690 -1;40757 -1;40833 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09355 B11328.33;19343 B11328.82;19836 B11328.36;20992 B11328.67;21067 B11328.37;26879 B11328.83;27225 B11328.116;31087 B11328.69;31241 B11328.41;26879 B11328.84;27225 B11328.117;31087 B11328.71;31241 B11328.45;36889 B11328.85;36977 B11328.105;38062 B11328.73;38105 B11328.49;35209 B11328.86;35386 B11328.52;35957 B11328.75;36091 B11328.53;39505 B11328.87;39596 B11328.56;40093 B11328.77;40198 B11328.57;39505 B11328.88;39596 B11328.60;40093 B11328.79;40198 B11328.61;40653 B11328.107;40690 B11328.106;40757 B11328.81;40833 B11328.65"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09352 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-256429) 33554432, degreeTerms% "09352 1;09354 -1;22568 -1;23065 -1;26714 -1;27192 -1;26879 -1;27225 -1;31087 -1;31241 -1;28941 -1;30624 -1;35667 -1;36963 -1;36889 -1;36977 -1;38062 -1;38105 -1;38518 -1;38608 -1;39343 -1;39434 -1;39505 -1;39596 -1;40093 -1;40198 -1;40410 -1;40465 -1;40583 -1;40624 -1;40653 -1;40690 -1;40757 -1;40833 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09354 B11328.115;22568 B11328.90;23065 B11328.38;26714 B11328.68;27192 B11328.39;26879 B11328.83;27225 B11328.116;31087 B11328.69;31241 B11328.41;28941 B11328.91;30624 B11328.46;35667 B11328.72;36963 B11328.47;36889 B11328.85;36977 B11328.105;38062 B11328.73;38105 B11328.49;38518 B11328.92;38608 B11328.54;39343 B11328.76;39434 B11328.55;39505 B11328.87;39596 B11328.56;40093 B11328.77;40198 B11328.57;40410 B11328.93;40465 B11328.62;40583 B11328.80;40624 B11328.63;40653 B11328.107;40690 B11328.106;40757 B11328.81;40833 B11328.65"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-256429) 33554432, degreeTerms% "09352 1;09354 -1;22568 -1;23065 -1;26714 -1;27192 -1;26879 -1;27225 -1;31087 -1;31241 -1;28941 -1;30624 -1;35667 -1;36963 -1;36889 -1;36977 -1;38062 -1;38105 -1;38518 -1;38608 -1;39343 -1;39434 -1;39505 -1;39596 -1;40093 -1;40198 -1;40410 -1;40465 -1;40583 -1;40624 -1;40653 -1;40690 -1;40757 -1;40833 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09352 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3332481) 67108864, degreeTerms% "09352 1;09353 -1;34747 -1;34831 -1;35000 -1;35340 -1;35209 -1;35386 -1;35957 -1;36091 -1;38518 -2;38608 -2;39343 -2;39434 -2;39505 -2;39596 -2;40093 -2;40198 -2;40410 -1;40465 -1;40583 -1;40624 -1;40653 -1;40690 -1;40757 -1;40833 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09353 B11328.33;34747 B11328.96;34831 B11328.50;35000 B11328.74;35340 B11328.51;35209 B11328.86;35386 B11328.52;35957 B11328.75;36091 B11328.53;38518 B11328.92;38608 B11328.54;39343 B11328.76;39434 B11328.55;39505 B11328.87;39596 B11328.56;40093 B11328.77;40198 B11328.57;38518 B11328.95;38608 B11328.58;39343 B11328.78;39434 B11328.59;39505 B11328.88;39596 B11328.60;40093 B11328.79;40198 B11328.61;40410 B11328.93;40465 B11328.62;40583 B11328.80;40624 B11328.63;40653 B11328.107;40690 B11328.106;40757 B11328.81;40833 B11328.65"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03648 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1100649) 67108864, degreeTerms% "03648 1;03651 -1;09363 -1;11610 -1;11641 -1;11907 -1;14108 -2;15263 -2;15294 -2;15703 -2;15570 -1;15821 -1;15837 -1;15890 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03651 B11328.133;09363 B11328.134;11610 B11328.135;11641 B11328.136;11907 B11328.137;14108 B11328.138;15263 B11328.139;15294 B11328.140;15703 B11328.141;14108 B11328.142;15263 B11328.143;15294 B11328.144;15703 B11328.145;15570 B11328.146;15821 B11328.147;15837 B11328.148;15890 B11328.149"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03648 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-371367) 33554432, degreeTerms% "03648 1;03652 -1;09362 -1;11610 -1;11639 -1;11907 -1;14106 -2;15263 -2;15292 -2;15703 -2;15568 -1;15821 -1;15835 -1;15890 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03652 B11328.133;09362 B11328.150;11610 B11328.135;11639 B11328.151;11907 B11328.137;14106 B11328.152;15263 B11328.139;15292 B11328.153;15703 B11328.141;14106 B11328.154;15263 B11328.143;15292 B11328.155;15703 B11328.145;15568 B11328.156;15821 B11328.147;15835 B11328.157;15890 B11328.149"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03648 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-372767) 33554432, degreeTerms% "03648 1;03650 -1;09459 -1;11641 -1;11639 -1;11907 -1;14304 -2;15294 -2;15292 -2;15703 -2;15696 -1;15837 -1;15835 -1;15890 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03650 B11328.133;09459 B11328.158;11639 B11328.151;11641 B11328.136;11907 B11328.137;14304 B11328.159;15292 B11328.153;15294 B11328.140;15703 B11328.141;14304 B11328.160;15292 B11328.155;15294 B11328.144;15703 B11328.145;15696 B11328.161;15835 B11328.157;15837 B11328.148;15890 B11328.149"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03648 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-246519) 33554432, degreeTerms% "03648 1;03649 -1;12202 -1;14108 -1;14106 -1;15263 -1;14304 -1;15294 -1;15292 -1;15703 -1;14392 -1;15570 -1;15568 -1;15821 -1;15696 -1;15837 -1;15835 -1;15890 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03649 B11328.162;12202 B11328.163;14106 B11328.152;14108 B11328.138;15263 B11328.139;14304 B11328.159;15292 B11328.153;15294 B11328.140;15703 B11328.141;14392 B11328.164;15568 B11328.156;15570 B11328.146;15821 B11328.147;15696 B11328.161;15835 B11328.157;15837 B11328.148;15890 B11328.149"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-246519) 33554432, degreeTerms% "03648 1;03649 -1;12202 -1;14108 -1;14106 -1;15263 -1;14304 -1;15294 -1;15292 -1;15703 -1;14392 -1;15570 -1;15568 -1;15821 -1;15696 -1;15837 -1;15835 -1;15890 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09358 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1118283) 67108864, degreeTerms% "09358 1;09363 -1;17895 -1;19844 -1;19853 -1;21068 -1;23127 -2;27239 -2;27247 -2;31246 -2;30720 -1;36984 -1;36989 -1;38106 -1;34834 -1;35394 -1;35404 -1;36094 -1;38671 -2;39710 -2;39723 -2;40276 -2;40512 -1;40769 -1;40779 -1;40870 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09363 B11328.150;17895 B11328.165;19844 B11328.166;19853 B11328.167;21068 B11328.168;23127 B11328.169;27239 B11328.170;27247 B11328.171;31246 B11328.172;23127 B11328.173;27239 B11328.174;27247 B11328.175;31246 B11328.176;30720 B11328.177;36984 B11328.178;36989 B11328.179;38106 B11328.180;34834 B11328.181;35394 B11328.182;35404 B11328.183;36094 B11328.184;38671 B11328.185;39710 B11328.186;39723 B11328.187;40276 B11328.188;38671 B11328.189;39710 B11328.190;39723 B11328.191;40276 B11328.192;40512 B11328.193;40769 B11328.194;40779 B11328.195;40870 B11328.196"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09358 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-133723) 16777216, degreeTerms% "09358 1;09362 -1;19355 -1;19844 -1;20995 -1;21068 -1;26905 -2;27239 -2;31095 -2;31246 -2;36909 -1;36984 -1;38065 -1;38106 -1;35219 -1;35394 -1;35960 -1;36094 -1;39605 -2;39710 -2;40200 -2;40276 -2;40693 -1;40769 -1;40834 -1;40870 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09362 B11328.150;19355 B11328.197;19844 B11328.166;20995 B11328.198;21068 B11328.168;26905 B11328.199;27239 B11328.170;31095 B11328.200;31246 B11328.172;26905 B11328.201;27239 B11328.174;31095 B11328.202;31246 B11328.176;36909 B11328.203;36984 B11328.178;38065 B11328.204;38106 B11328.180;35219 B11328.205;35394 B11328.182;35960 B11328.206;36094 B11328.184;39605 B11328.207;39710 B11328.186;40200 B11328.208;40276 B11328.188;39605 B11328.209;39710 B11328.190;40200 B11328.210;40276 B11328.192;40693 B11328.211;40769 B11328.194;40834 B11328.212;40870 B11328.196"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09358 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-471783) 33554432, degreeTerms% "09358 1;09361 -1;19360 -1;19853 -1;20995 -1;21068 -1;26928 -2;27247 -2;31095 -2;31246 -2;36930 -1;36989 -1;38065 -1;38106 -1;35225 -1;35404 -1;35960 -1;36094 -1;39618 -2;39723 -2;40200 -2;40276 -2;40703 -1;40779 -1;40834 -1;40870 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09361 B11328.150;19360 B11328.213;19853 B11328.167;20995 B11328.198;21068 B11328.168;26928 B11328.214;27247 B11328.171;31095 B11328.200;31246 B11328.172;26928 B11328.215;27247 B11328.175;31095 B11328.202;31246 B11328.176;36930 B11328.216;36989 B11328.179;38065 B11328.204;38106 B11328.180;35225 B11328.217;35404 B11328.183;35960 B11328.206;36094 B11328.184;39618 B11328.218;39723 B11328.187;40200 B11328.208;40276 B11328.188;39618 B11328.219;39723 B11328.191;40200 B11328.210;40276 B11328.192;40703 B11328.220;40779 B11328.195;40834 B11328.212;40870 B11328.196"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11424

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09358 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-481335) 33554432, degreeTerms% "09358 1;09360 -1;22620 -1;23127 -1;26905 -1;27239 -1;26928 -1;27247 -1;31095 -1;31246 -1;30375 -1;30720 -1;36909 -1;36984 -1;36930 -1;36989 -1;38065 -1;38106 -1;38610 -1;38671 -1;39605 -1;39710 -1;39618 -1;39723 -1;40200 -1;40276 -1;40466 -1;40512 -1;40693 -1;40769 -1;40703 -1;40779 -1;40834 -1;40870 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09360 B11328.221;22620 B11328.222;23127 B11328.169;26905 B11328.199;27239 B11328.170;26928 B11328.214;27247 B11328.171;31095 B11328.200;31246 B11328.172;30375 B11328.223;30720 B11328.177;36909 B11328.203;36984 B11328.178;36930 B11328.216;36989 B11328.179;38065 B11328.204;38106 B11328.180;38610 B11328.224;38671 B11328.185;39605 B11328.207;39710 B11328.186;39618 B11328.218;39723 B11328.187;40200 B11328.208;40276 B11328.188;40466 B11328.225;40512 B11328.193;40693 B11328.211;40769 B11328.194;40703 B11328.220;40779 B11328.195;40834 B11328.212;40870 B11328.196"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-481335) 33554432, degreeTerms% "09358 1;09360 -1;22620 -1;23127 -1;26905 -1;27239 -1;26928 -1;27247 -1;31095 -1;31246 -1;30375 -1;30720 -1;36909 -1;36984 -1;36930 -1;36989 -1;38065 -1;38106 -1;38610 -1;38671 -1;39605 -1;39710 -1;39618 -1;39723 -1;40200 -1;40276 -1;40466 -1;40512 -1;40693 -1;40769 -1;40703 -1;40779 -1;40834 -1;40870 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09358 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2604357) 67108864, degreeTerms% "09358 1;09359 -1;34750 -1;34834 -1;35219 -1;35394 -1;35225 -1;35404 -1;35960 -1;36094 -1;38610 -2;38671 -2;39605 -2;39710 -2;39618 -2;39723 -2;40200 -2;40276 -2;40466 -1;40512 -1;40693 -1;40769 -1;40703 -1;40779 -1;40834 -1;40870 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09359 B11328.150;34750 B11328.226;34834 B11328.181;35219 B11328.205;35394 B11328.182;35225 B11328.217;35404 B11328.183;35960 B11328.206;36094 B11328.184;38610 B11328.224;38671 B11328.185;39605 B11328.207;39710 B11328.186;39618 B11328.218;39723 B11328.187;40200 B11328.208;40276 B11328.188;38610 B11328.227;38671 B11328.189;39605 B11328.209;39710 B11328.190;39618 B11328.219;39723 B11328.191;40200 B11328.210;40276 B11328.192;40466 B11328.225;40512 B11328.193;40693 B11328.211;40769 B11328.194;40703 B11328.220;40779 B11328.195;40834 B11328.212;40870 B11328.196"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03661 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1171737) 67108864, degreeTerms% "03661 1;03664 -1;09368 -1;11616 -2;11911 -1;14114 -2;15270 -4;15708 -2;15575 -1;15827 -2;15895 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03664 B11328.133;09368 B11328.150;11616 B11328.135;11616 B11328.151;11911 B11328.137;14114 B11328.152;15270 B11328.139;15270 B11328.153;15708 B11328.141;14114 B11328.154;15270 B11328.143;15270 B11328.155;15708 B11328.145;15575 B11328.156;15827 B11328.228;15827 B11328.157;15895 B11328.149"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03661 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-191743) 33554432, degreeTerms% "03661 1;03663 -1;09386 -1;11616 -1;11658 -1;11911 -1;14154 -2;15270 -2;15318 -2;15708 -2;15606 -1;15827 -1;15851 -1;15895 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03663 B11328.229;09386 B11328.134;11616 B11328.135;11658 B11328.136;11911 B11328.137;14154 B11328.138;15270 B11328.139;15318 B11328.140;15708 B11328.141;14154 B11328.142;15270 B11328.143;15318 B11328.144;15708 B11328.145;15606 B11328.146;15827 B11328.228;15851 B11328.148;15895 B11328.149"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-191743) 33554432, degreeTerms% "03661 1;03663 -1;09386 -1;11616 -1;11658 -1;11911 -1;14154 -2;15270 -2;15318 -2;15708 -2;15606 -1;15827 -1;15851 -1;15895 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03661 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-496669) 67108864, degreeTerms% "03661 1;03662 -1;12208 -1;14114 -1;14154 -2;15270 -2;15318 -1;15708 -1;14397 -1;15575 -1;15606 -2;15827 -2;15851 -1;15895 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03662 B11328.162;12208 B11328.163;14114 B11328.152;14154 B11328.138;15270 B11328.139;14154 B11328.159;15270 B11328.153;15318 B11328.140;15708 B11328.141;14397 B11328.164;15575 B11328.156;15606 B11328.146;15827 B11328.228;15606 B11328.161;15827 B11328.157;15851 B11328.148;15895 B11328.149"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-496669) 67108864, degreeTerms% "03661 1;03662 -1;12208 -1;14114 -1;14154 -2;15270 -2;15318 -1;15708 -1;14397 -1;15575 -1;15606 -2;15827 -2;15851 -1;15895 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09364 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-914951) 33554432, degreeTerms% "09364 1;09368 -1;17896 -1;19845 -2;21069 -1;23128 -2;27240 -4;31247 -2;30721 -1;36985 -2;38107 -1;34835 -1;35395 -2;36095 -1;38672 -2;39711 -4;40277 -2;40513 -1;40770 -2;40871 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09368 B11328.150;17896 B11328.165;19845 B11328.166;19845 B11328.167;21069 B11328.168;23128 B11328.169;27240 B11328.170;27240 B11328.171;31247 B11328.172;23128 B11328.173;27240 B11328.174;27240 B11328.175;31247 B11328.176;30721 B11328.177;36985 B11328.230;36985 B11328.179;38107 B11328.180;34835 B11328.181;35395 B11328.182;35395 B11328.183;36095 B11328.184;38672 B11328.185;39711 B11328.186;39711 B11328.187;40277 B11328.188;38672 B11328.189;39711 B11328.190;39711 B11328.191;40277 B11328.192;40513 B11328.193;40770 B11328.194;40770 B11328.195;40871 B11328.196"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09364 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (58753) 16777216, degreeTerms% "09364 1;09367 -1;19356 -1;19845 -1;20996 -1;21069 -1;26907 -2;27240 -2;31096 -2;31247 -2;36911 -1;36985 -1;38066 -1;38107 -1;35220 -1;35395 -1;35961 -1;36095 -1;39606 -2;39711 -2;40201 -2;40277 -2;40694 -1;40770 -1;40835 -1;40871 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09367 B11328.231;19356 B11328.197;19845 B11328.166;20996 B11328.198;21069 B11328.168;26907 B11328.199;27240 B11328.170;31096 B11328.200;31247 B11328.172;26907 B11328.201;27240 B11328.174;31096 B11328.202;31247 B11328.176;36911 B11328.203;36985 B11328.230;38066 B11328.204;38107 B11328.180;35220 B11328.205;35395 B11328.182;35961 B11328.206;36095 B11328.184;39606 B11328.207;39711 B11328.186;40201 B11328.208;40277 B11328.188;39606 B11328.209;39711 B11328.190;40201 B11328.210;40277 B11328.192;40694 B11328.211;40770 B11328.194;40835 B11328.212;40871 B11328.196"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (58753) 16777216, degreeTerms% "09364 1;09367 -1;19356 -1;19845 -1;20996 -1;21069 -1;26907 -2;27240 -2;31096 -2;31247 -2;36911 -1;36985 -1;38066 -1;38107 -1;35220 -1;35395 -1;35961 -1;36095 -1;39606 -2;39711 -2;40201 -2;40277 -2;40694 -1;40770 -1;40835 -1;40871 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09364 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-268065) 67108864, degreeTerms% "09364 1;09366 -1;22621 -1;23128 -1;26907 -2;27240 -2;31096 -1;31247 -1;30376 -1;30721 -1;36911 -2;36985 -2;38066 -1;38107 -1;38611 -1;38672 -1;39606 -2;39711 -2;40201 -1;40277 -1;40467 -1;40513 -1;40694 -2;40770 -2;40835 -1;40871 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09366 B11328.221;22621 B11328.222;23128 B11328.169;26907 B11328.199;27240 B11328.170;26907 B11328.214;27240 B11328.171;31096 B11328.200;31247 B11328.172;30376 B11328.223;30721 B11328.177;36911 B11328.203;36985 B11328.230;36911 B11328.216;36985 B11328.179;38066 B11328.204;38107 B11328.180;38611 B11328.224;38672 B11328.185;39606 B11328.207;39711 B11328.186;39606 B11328.218;39711 B11328.187;40201 B11328.208;40277 B11328.188;40467 B11328.225;40513 B11328.193;40694 B11328.211;40770 B11328.194;40694 B11328.220;40770 B11328.195;40835 B11328.212;40871 B11328.196"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-268065) 67108864, degreeTerms% "09364 1;09366 -1;22621 -1;23128 -1;26907 -2;27240 -2;31096 -1;31247 -1;30376 -1;30721 -1;36911 -2;36985 -2;38066 -1;38107 -1;38611 -1;38672 -1;39606 -2;39711 -2;40201 -1;40277 -1;40467 -1;40513 -1;40694 -2;40770 -2;40835 -1;40871 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09364 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-672523) 16777216, degreeTerms% "09364 1;09365 -1;34751 -1;34835 -1;35220 -2;35395 -2;35961 -1;36095 -1;38611 -2;38672 -2;39606 -4;39711 -4;40201 -2;40277 -2;40467 -1;40513 -1;40694 -2;40770 -2;40835 -1;40871 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09365 B11328.150;34751 B11328.226;34835 B11328.181;35220 B11328.205;35395 B11328.182;35220 B11328.217;35395 B11328.183;35961 B11328.206;36095 B11328.184;38611 B11328.224;38672 B11328.185;39606 B11328.207;39711 B11328.186;39606 B11328.218;39711 B11328.187;40201 B11328.208;40277 B11328.188;38611 B11328.227;38672 B11328.189;39606 B11328.209;39711 B11328.190;39606 B11328.219;39711 B11328.191;40201 B11328.210;40277 B11328.192;40467 B11328.225;40513 B11328.193;40694 B11328.211;40770 B11328.194;40694 B11328.220;40770 B11328.195;40835 B11328.212;40871 B11328.196"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03680 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2181923) 67108864, degreeTerms% "03680 1;03685 -1;09375 -1;11623 -1;11648 -1;11917 -1;14063 -1;15270 -1;15299 -1;15715 -1;14121 -1;15277 -1;15313 -1;15721 -1;15526 -1;15827 -1;15847 -1;15901 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03685 B11328.133;09375 B11328.150;11623 B11328.135;11648 B11328.151;11917 B11328.137;14063 B11328.152;15270 B11328.232;15299 B11328.153;15715 B11328.141;14121 B11328.154;15277 B11328.233;15313 B11328.155;15721 B11328.145;15526 B11328.156;15827 B11328.147;15847 B11328.234;15901 B11328.149"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03680 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-551001) 33554432, degreeTerms% "03680 1;03684 -1;09393 -1;11623 -1;11677 -1;11917 -1;14133 -1;15270 -1;15342 -1;15715 -1;14161 -1;15277 -1;15349 -1;15721 -1;15585 -1;15827 -1;15865 -1;15901 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03684 B11328.133;09393 B11328.134;11623 B11328.135;11677 B11328.136;11917 B11328.137;14133 B11328.138;15270 B11328.232;15342 B11328.140;15715 B11328.141;14161 B11328.142;15277 B11328.233;15349 B11328.144;15721 B11328.145;15585 B11328.146;15827 B11328.147;15865 B11328.148;15901 B11328.149"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03680 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-167069) 16777216, degreeTerms% "03680 1;03683 -1;09466 -1;11648 -1;11677 -1;11917 -1;14265 -1;15299 -1;15342 -1;15715 -1;14311 -1;15313 -1;15349 -1;15721 -1;15673 -1;15847 -1;15865 -1;15901 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03683 B11328.133;09466 B11328.158;11648 B11328.151;11677 B11328.136;11917 B11328.137;14265 B11328.159;15299 B11328.153;15342 B11328.140;15715 B11328.141;14311 B11328.160;15313 B11328.155;15349 B11328.144;15721 B11328.145;15673 B11328.161;15847 B11328.234;15865 B11328.148;15901 B11328.149"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03680 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-581639) 67108864, degreeTerms% "03680 1;03682 -1;12160 -1;14063 -1;14133 -1;15270 -1;14265 -1;15299 -1;15342 -1;15715 -1;14365 -1;15526 -1;15585 -1;15827 -1;15673 -1;15847 -1;15865 -1;15901 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03682 B11328.133;12160 B11328.163;14063 B11328.152;14133 B11328.138;15270 B11328.232;14265 B11328.159;15299 B11328.153;15342 B11328.140;15715 B11328.141;14365 B11328.164;15526 B11328.156;15585 B11328.146;15827 B11328.147;15673 B11328.161;15847 B11328.234;15865 B11328.148;15901 B11328.149"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03680 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-327497) 33554432, degreeTerms% "03680 1;03681 -1;12215 -1;14121 -1;14161 -1;15277 -1;14311 -1;15313 -1;15349 -1;15721 -1;14365 -1;15526 -1;15585 -1;15827 -1;15673 -1;15847 -1;15865 -1;15901 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03681 B11328.133;12215 B11328.235;14121 B11328.154;14161 B11328.142;15277 B11328.233;14311 B11328.160;15313 B11328.155;15349 B11328.144;15721 B11328.145;14365 B11328.164;15526 B11328.156;15585 B11328.146;15827 B11328.147;15673 B11328.161;15847 B11328.234;15865 B11328.148;15901 B11328.149"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1207867) 67108864, degreeTerms% "09369 1;09375 -1;17897 -1;19846 -1;19854 -1;21070 -1;23119 -1;27240 -1;27248 -1;31248 -1;23129 -1;27241 -1;27250 -1;31249 -1;30712 -1;36985 -1;36991 -1;38108 -1;34837 -1;35398 -1;35407 -1;36098 -1;38673 -1;39712 -1;39724 -1;40278 -1;38674 -1;39713 -1;39725 -1;40279 -1;40514 -1;40771 -1;40780 -1;40872 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09375 B11328.150;17897 B11328.165;19846 B11328.166;19854 B11328.167;21070 B11328.168;23119 B11328.169;27240 B11328.236;27248 B11328.171;31248 B11328.172;23129 B11328.173;27241 B11328.237;27250 B11328.175;31249 B11328.176;30712 B11328.177;36985 B11328.178;36991 B11328.238;38108 B11328.180;34837 B11328.181;35398 B11328.182;35407 B11328.183;36098 B11328.184;38673 B11328.185;39712 B11328.186;39724 B11328.187;40278 B11328.188;38674 B11328.189;39713 B11328.190;39725 B11328.191;40279 B11328.192;40514 B11328.193;40771 B11328.194;40780 B11328.195;40872 B11328.196"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1219479) 67108864, degreeTerms% "09369 1;09374 -1;19357 -1;19846 -1;20997 -1;21070 -1;26906 -1;27240 -1;31097 -1;31248 -1;26908 -1;27241 -1;31098 -1;31249 -1;36910 -1;36985 -1;38067 -1;38108 -1;35222 -1;35398 -1;35963 -1;36098 -1;39607 -1;39712 -1;40202 -1;40278 -1;39608 -1;39713 -1;40203 -1;40279 -1;40695 -1;40771 -1;40836 -1;40872 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09374 B11328.150;19357 B11328.197;19846 B11328.166;20997 B11328.198;21070 B11328.168;26906 B11328.199;27240 B11328.236;31097 B11328.200;31248 B11328.172;26908 B11328.201;27241 B11328.237;31098 B11328.202;31249 B11328.176;36910 B11328.203;36985 B11328.178;38067 B11328.204;38108 B11328.180;35222 B11328.205;35398 B11328.182;35963 B11328.206;36098 B11328.184;39607 B11328.207;39712 B11328.186;40202 B11328.208;40278 B11328.188;39608 B11328.209;39713 B11328.190;40203 B11328.210;40279 B11328.192;40695 B11328.211;40771 B11328.194;40836 B11328.212;40872 B11328.196"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-494575) 33554432, degreeTerms% "09369 1;09373 -1;19361 -1;19854 -1;20997 -1;21070 -1;26918 -1;27248 -1;31097 -1;31248 -1;26929 -1;27250 -1;31098 -1;31249 -1;36920 -1;36991 -1;38067 -1;38108 -1;35227 -1;35407 -1;35963 -1;36098 -1;39619 -1;39724 -1;40202 -1;40278 -1;39620 -1;39725 -1;40203 -1;40279 -1;40704 -1;40780 -1;40836 -1;40872 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09373 B11328.150;19361 B11328.213;19854 B11328.167;20997 B11328.198;21070 B11328.168;26918 B11328.214;27248 B11328.171;31097 B11328.200;31248 B11328.172;26929 B11328.215;27250 B11328.175;31098 B11328.202;31249 B11328.176;36920 B11328.216;36991 B11328.238;38067 B11328.204;38108 B11328.180;35227 B11328.217;35407 B11328.183;35963 B11328.206;36098 B11328.184;39619 B11328.218;39724 B11328.187;40202 B11328.208;40278 B11328.188;39620 B11328.219;39725 B11328.191;40203 B11328.210;40279 B11328.192;40704 B11328.220;40780 B11328.195;40836 B11328.212;40872 B11328.196"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-698465) 33554432, degreeTerms% "09369 1;09372 -1;22613 -1;23119 -1;26906 -1;27240 -1;26918 -1;27248 -1;31097 -1;31248 -1;30368 -1;30712 -1;36910 -1;36985 -1;36920 -1;36991 -1;38067 -1;38108 -1;38612 -1;38673 -1;39607 -1;39712 -1;39619 -1;39724 -1;40202 -1;40278 -1;40468 -1;40514 -1;40695 -1;40771 -1;40704 -1;40780 -1;40836 -1;40872 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09372 B11328.150;22613 B11328.222;23119 B11328.169;26906 B11328.199;27240 B11328.236;26918 B11328.214;27248 B11328.171;31097 B11328.200;31248 B11328.172;30368 B11328.223;30712 B11328.177;36910 B11328.203;36985 B11328.178;36920 B11328.216;36991 B11328.238;38067 B11328.204;38108 B11328.180;38612 B11328.224;38673 B11328.185;39607 B11328.207;39712 B11328.186;39619 B11328.218;39724 B11328.187;40202 B11328.208;40278 B11328.188;40468 B11328.225;40514 B11328.193;40695 B11328.211;40771 B11328.194;40704 B11328.220;40780 B11328.195;40836 B11328.212;40872 B11328.196"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-744769) 67108864, degreeTerms% "09369 1;09371 -1;22622 -1;23129 -1;26908 -1;27241 -1;26929 -1;27250 -1;31098 -1;31249 -1;30368 -1;30712 -1;36910 -1;36985 -1;36920 -1;36991 -1;38067 -1;38108 -1;38613 -1;38674 -1;39608 -1;39713 -1;39620 -1;39725 -1;40203 -1;40279 -1;40468 -1;40514 -1;40695 -1;40771 -1;40704 -1;40780 -1;40836 -1;40872 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09371 B11328.150;22622 B11328.239;23129 B11328.173;26908 B11328.201;27241 B11328.237;26929 B11328.215;27250 B11328.175;31098 B11328.202;31249 B11328.176;30368 B11328.223;30712 B11328.177;36910 B11328.203;36985 B11328.178;36920 B11328.216;36991 B11328.238;38067 B11328.204;38108 B11328.180;38613 B11328.227;38674 B11328.189;39608 B11328.209;39713 B11328.190;39620 B11328.219;39725 B11328.191;40203 B11328.210;40279 B11328.192;40468 B11328.225;40514 B11328.193;40695 B11328.211;40771 B11328.194;40704 B11328.220;40780 B11328.195;40836 B11328.212;40872 B11328.196"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09369 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2680013) 67108864, degreeTerms% "09369 1;09370 -1;34753 -1;34837 -1;35222 -1;35398 -1;35227 -1;35407 -1;35963 -1;36098 -1;38612 -1;38673 -1;39607 -1;39712 -1;39619 -1;39724 -1;40202 -1;40278 -1;38613 -1;38674 -1;39608 -1;39713 -1;39620 -1;39725 -1;40203 -1;40279 -1;40468 -1;40514 -1;40695 -1;40771 -1;40704 -1;40780 -1;40836 -1;40872 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09370 B11328.150;34753 B11328.226;34837 B11328.181;35222 B11328.205;35398 B11328.182;35227 B11328.217;35407 B11328.183;35963 B11328.206;36098 B11328.184;38612 B11328.224;38673 B11328.185;39607 B11328.207;39712 B11328.186;39619 B11328.218;39724 B11328.187;40202 B11328.208;40278 B11328.188;38613 B11328.227;38674 B11328.189;39608 B11328.209;39713 B11328.190;39620 B11328.219;39725 B11328.191;40203 B11328.210;40279 B11328.192;40468 B11328.225;40514 B11328.193;40695 B11328.211;40771 B11328.194;40704 B11328.220;40780 B11328.195;40836 B11328.212;40872 B11328.196"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09376 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (72553) 67108864, degreeTerms% "09376 1;09381 -1;17898 -1;19848 -1;19856 -1;21071 -1;23131 -2;27242 -2;27251 -2;31250 -2;30723 -1;36986 -1;36992 -1;38109 -1;34836 -1;35397 -1;35406 -1;36097 -1;38675 -2;39714 -2;39726 -2;40280 -2;40515 -1;40772 -1;40781 -1;40873 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09381 B11328.150;17898 B11328.165;19848 B11328.166;19856 B11328.167;21071 B11328.168;23131 B11328.169;27242 B11328.170;27251 B11328.171;31250 B11328.172;23131 B11328.173;27242 B11328.174;27251 B11328.175;31250 B11328.176;30723 B11328.177;36986 B11328.178;36992 B11328.179;38109 B11328.180;34836 B11328.181;35397 B11328.182;35406 B11328.183;36097 B11328.184;38675 B11328.185;39714 B11328.186;39726 B11328.187;40280 B11328.188;38675 B11328.189;39714 B11328.190;39726 B11328.191;40280 B11328.192;40515 B11328.193;40772 B11328.194;40781 B11328.195;40873 B11328.196"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09376 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (223641) 33554432, degreeTerms% "09376 1;09380 -1;19358 -1;19848 -1;20998 -1;21071 -1;26909 -2;27242 -2;31099 -2;31250 -2;36912 -1;36986 -1;38068 -1;38109 -1;35221 -1;35397 -1;35962 -1;36097 -1;39609 -2;39714 -2;40204 -2;40280 -2;40696 -1;40772 -1;40837 -1;40873 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09380 B11328.150;19358 B11328.197;19848 B11328.166;20998 B11328.198;21071 B11328.168;26909 B11328.199;27242 B11328.170;31099 B11328.200;31250 B11328.172;26909 B11328.201;27242 B11328.174;31099 B11328.202;31250 B11328.176;36912 B11328.203;36986 B11328.178;38068 B11328.204;38109 B11328.180;35221 B11328.205;35397 B11328.182;35962 B11328.206;36097 B11328.184;39609 B11328.207;39714 B11328.186;40204 B11328.208;40280 B11328.188;39609 B11328.209;39714 B11328.190;40204 B11328.210;40280 B11328.192;40696 B11328.211;40772 B11328.194;40837 B11328.212;40873 B11328.196"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09376 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (280221) 67108864, degreeTerms% "09376 1;09379 -1;19362 -1;19856 -1;20998 -1;21071 -1;26930 -2;27251 -2;31099 -2;31250 -2;36931 -1;36992 -1;38068 -1;38109 -1;35226 -1;35406 -1;35962 -1;36097 -1;39621 -2;39726 -2;40204 -2;40280 -2;40705 -1;40781 -1;40837 -1;40873 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09379 B11328.150;19362 B11328.213;19856 B11328.167;20998 B11328.198;21071 B11328.168;26930 B11328.214;27251 B11328.171;31099 B11328.200;31250 B11328.172;26930 B11328.215;27251 B11328.175;31099 B11328.202;31250 B11328.176;36931 B11328.216;36992 B11328.179;38068 B11328.204;38109 B11328.180;35226 B11328.217;35406 B11328.183;35962 B11328.206;36097 B11328.184;39621 B11328.218;39726 B11328.187;40204 B11328.208;40280 B11328.188;39621 B11328.219;39726 B11328.191;40204 B11328.210;40280 B11328.192;40705 B11328.220;40781 B11328.195;40837 B11328.212;40873 B11328.196"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09376 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-443905) 67108864, degreeTerms% "09376 1;09378 -1;22623 -1;23131 -1;26909 -1;27242 -1;26930 -1;27251 -1;31099 -1;31250 -1;30377 -1;30723 -1;36912 -1;36986 -1;36931 -1;36992 -1;38068 -1;38109 -1;38614 -1;38675 -1;39609 -1;39714 -1;39621 -1;39726 -1;40204 -1;40280 -1;40469 -1;40515 -1;40696 -1;40772 -1;40705 -1;40781 -1;40837 -1;40873 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09378 B11328.221;22623 B11328.222;23131 B11328.169;26909 B11328.199;27242 B11328.170;26930 B11328.214;27251 B11328.171;31099 B11328.200;31250 B11328.172;30377 B11328.223;30723 B11328.177;36912 B11328.203;36986 B11328.178;36931 B11328.216;36992 B11328.179;38068 B11328.204;38109 B11328.180;38614 B11328.224;38675 B11328.185;39609 B11328.207;39714 B11328.186;39621 B11328.218;39726 B11328.187;40204 B11328.208;40280 B11328.188;40469 B11328.225;40515 B11328.193;40696 B11328.211;40772 B11328.194;40705 B11328.220;40781 B11328.195;40837 B11328.212;40873 B11328.196"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-443905) 67108864, degreeTerms% "09376 1;09378 -1;22623 -1;23131 -1;26909 -1;27242 -1;26930 -1;27251 -1;31099 -1;31250 -1;30377 -1;30723 -1;36912 -1;36986 -1;36931 -1;36992 -1;38068 -1;38109 -1;38614 -1;38675 -1;39609 -1;39714 -1;39621 -1;39726 -1;40204 -1;40280 -1;40469 -1;40515 -1;40696 -1;40772 -1;40705 -1;40781 -1;40837 -1;40873 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09376 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-742335) 67108864, degreeTerms% "09376 1;09377 -1;34752 -1;34836 -1;35221 -1;35397 -1;35226 -1;35406 -1;35962 -1;36097 -1;38614 -2;38675 -2;39609 -2;39714 -2;39621 -2;39726 -2;40204 -2;40280 -2;40469 -1;40515 -1;40696 -1;40772 -1;40705 -1;40781 -1;40837 -1;40873 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09377 B11328.150;34752 B11328.226;34836 B11328.181;35221 B11328.205;35397 B11328.182;35226 B11328.217;35406 B11328.183;35962 B11328.206;36097 B11328.184;38614 B11328.224;38675 B11328.185;39609 B11328.207;39714 B11328.186;39621 B11328.218;39726 B11328.187;40204 B11328.208;40280 B11328.188;38614 B11328.227;38675 B11328.189;39609 B11328.209;39714 B11328.190;39621 B11328.219;39726 B11328.191;40204 B11328.210;40280 B11328.192;40469 B11328.225;40515 B11328.193;40696 B11328.211;40772 B11328.194;40705 B11328.220;40781 B11328.195;40837 B11328.212;40873 B11328.196"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03657 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-58671) 67108864, degreeTerms% "03657 1;03659 -1;09387 -1;11615 -1;11659 -1;11910 -1;14156 -2;15269 -2;15319 -2;15707 -2;15608 -1;15826 -1;15852 -1;15894 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03659 B11328.133;09387 B11328.158;11615 B11328.151;11659 B11328.136;11910 B11328.137;14156 B11328.159;15269 B11328.153;15319 B11328.140;15707 B11328.141;14156 B11328.160;15269 B11328.155;15319 B11328.144;15707 B11328.145;15608 B11328.161;15826 B11328.157;15852 B11328.148;15894 B11328.149"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11440
end
