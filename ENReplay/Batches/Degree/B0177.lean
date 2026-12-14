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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11328

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03549 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1656227) 67108864, degreeTerms% "03549 1;03550 -1;09310 -1;11312 -1;11523 -1;11844 -1;13713 -1;14903 -1;15181 -1;15524 -1;13813 -1;14965 -1;15188 -1;15530 -1;15186 -1;15529 -1;15808 -1;15844 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03550 B11328.0;09310 B11328.1;11312 B11328.2;13713 B11328.3;14903 B11328.4;13813 B11328.5;14965 B11328.6;15186 B11328.7;15529 B11328.8;11523 B11328.9;11844 B11328.10;15181 B11328.11;15524 B11328.12;15188 B11328.13;15530 B11328.14;15808 B11328.15;15844 B11328.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03549 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-670851) 33554432, degreeTerms% "03549 1;03558 -1;08491 -1;11312 -1;11272 -1;11844 -1;11270 -1;14903 -1;14889 -1;15524 -1;11309 -1;14965 -1;14902 -1;15530 -1;11842 -1;15529 -1;15521 -1;15844 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03558 B11328.0;08491 B11328.17;11270 B11328.18;11309 B11328.19;11842 B11328.20;11272 B11328.21;14889 B11328.22;14902 B11328.23;15521 B11328.24;11312 B11328.2;14903 B11328.4;14965 B11328.6;15529 B11328.8;11844 B11328.10;15524 B11328.12;15530 B11328.14;15844 B11328.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03549 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-156277) 33554432, degreeTerms% "03549 1;03552 -1;09207 -1;11523 -1;11272 -1;11844 -1;13684 -1;15181 -1;14889 -1;15524 -1;13711 -1;15188 -1;14902 -1;15530 -1;15177 -1;15808 -1;15521 -1;15844 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03552 B11328.0;09207 B11328.25;11272 B11328.21;13684 B11328.26;14889 B11328.22;13711 B11328.27;14902 B11328.23;15177 B11328.28;15521 B11328.24;11523 B11328.9;11844 B11328.10;15181 B11328.11;15524 B11328.12;15188 B11328.13;15530 B11328.14;15808 B11328.15;15844 B11328.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03549 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-35929) 33554432, degreeTerms% "03549 1;03555 -1;09205 -1;13713 -1;11270 -1;14903 -1;13684 -1;15181 -1;14889 -1;15524 -1;11520 -1;15186 -1;11842 -1;15529 -1;15177 -1;15808 -1;15521 -1;15844 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03555 B11328.29;09205 B11328.30;11270 B11328.18;11520 B11328.31;11842 B11328.20;13684 B11328.26;14889 B11328.22;15177 B11328.28;15521 B11328.24;13713 B11328.3;14903 B11328.4;15186 B11328.7;15529 B11328.8;15181 B11328.11;15524 B11328.12;15808 B11328.15;15844 B11328.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03549 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1504767) 33554432, degreeTerms% "03549 1;03554 -1;09306 -1;13813 -1;11309 -1;14965 -1;13711 -1;15188 -1;14902 -1;15530 -1;11520 -1;15186 -1;11842 -1;15529 -1;15177 -1;15808 -1;15521 -1;15844 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03554 B11328.0;09306 B11328.32;11309 B11328.19;11520 B11328.31;11842 B11328.20;13711 B11328.27;14902 B11328.23;15177 B11328.28;15521 B11328.24;13813 B11328.5;14965 B11328.6;15186 B11328.7;15529 B11328.8;15188 B11328.13;15530 B11328.14;15808 B11328.15;15844 B11328.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-699969) 67108864, degreeTerms% "09304 1;09310 -1;17887 -1;19790 -1;19834 -1;21060 -1;23058 -1;27169 -1;27227 -1;31223 -1;23071 -1;27176 -1;27228 -1;31224 -1;30621 -1;36946 -1;36979 -1;38094 -1;34822 -1;35327 -1;35379 -1;36072 -1;38596 -1;39422 -1;39593 -1;40186 -1;38597 -1;39423 -1;39594 -1;40187 -1;40458 -1;40617 -1;40688 -1;40826 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09310 B11328.33;17887 B11328.34;19790 B11328.35;19834 B11328.36;21060 B11328.37;23058 B11328.38;27169 B11328.39;27227 B11328.40;31223 B11328.41;23071 B11328.42;27176 B11328.43;27228 B11328.44;31224 B11328.45;30621 B11328.46;36946 B11328.47;36979 B11328.48;38094 B11328.49;34822 B11328.50;35327 B11328.51;35379 B11328.52;36072 B11328.53;38596 B11328.54;39422 B11328.55;39593 B11328.56;40186 B11328.57;38597 B11328.58;39423 B11328.59;39594 B11328.60;40187 B11328.61;40458 B11328.62;40617 B11328.63;40688 B11328.64;40826 B11328.65"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (54411) 33554432, degreeTerms% "09304 1;09309 -1;18894 -1;19790 -1;20978 -1;21060 -1;26691 -1;27169 -1;31060 -1;31223 -1;26698 -1;27176 -1;31062 -1;31224 -1;35643 -1;36946 -1;38050 -1;38094 -1;34971 -1;35327 -1;35938 -1;36072 -1;39331 -1;39422 -1;40081 -1;40186 -1;39332 -1;39423 -1;40082 -1;40187 -1;40576 -1;40617 -1;40750 -1;40826 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09309 B11328.33;18894 B11328.66;19790 B11328.35;20978 B11328.67;21060 B11328.37;26691 B11328.68;27169 B11328.39;31060 B11328.69;31223 B11328.41;26698 B11328.70;27176 B11328.43;31062 B11328.71;31224 B11328.45;35643 B11328.72;36946 B11328.47;38050 B11328.73;38094 B11328.49;34971 B11328.74;35327 B11328.51;35938 B11328.75;36072 B11328.53;39331 B11328.76;39422 B11328.55;40081 B11328.77;40186 B11328.57;39332 B11328.78;39423 B11328.59;40082 B11328.79;40187 B11328.61;40576 B11328.80;40617 B11328.63;40750 B11328.81;40826 B11328.65"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-231289) 16777216, degreeTerms% "09304 1;09308 -1;19341 -1;19834 -1;20978 -1;21060 -1;26887 -1;27227 -1;31060 -1;31223 -1;26889 -1;27228 -1;31062 -1;31224 -1;36898 -1;36979 -1;38050 -1;38094 -1;35200 -1;35379 -1;35938 -1;36072 -1;39502 -1;39593 -1;40081 -1;40186 -1;39503 -1;39594 -1;40082 -1;40187 -1;40651 -1;40688 -1;40750 -1;40826 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09308 B11328.33;19341 B11328.82;19834 B11328.36;20978 B11328.67;21060 B11328.37;26887 B11328.83;27227 B11328.40;31060 B11328.69;31223 B11328.41;26889 B11328.84;27228 B11328.44;31062 B11328.71;31224 B11328.45;36898 B11328.85;36979 B11328.48;38050 B11328.73;38094 B11328.49;35200 B11328.86;35379 B11328.52;35938 B11328.75;36072 B11328.53;39502 B11328.87;39593 B11328.56;40081 B11328.77;40186 B11328.57;39503 B11328.88;39594 B11328.60;40082 B11328.79;40187 B11328.61;40651 B11328.89;40688 B11328.64;40750 B11328.81;40826 B11328.65"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (29839) 16777216, degreeTerms% "09304 1;09307 -1;22560 -1;23058 -1;26691 -1;27169 -1;26887 -1;27227 -1;31060 -1;31223 -1;28938 -1;30621 -1;35643 -1;36946 -1;36898 -1;36979 -1;38050 -1;38094 -1;38502 -1;38596 -1;39331 -1;39422 -1;39502 -1;39593 -1;40081 -1;40186 -1;40403 -1;40458 -1;40576 -1;40617 -1;40651 -1;40688 -1;40750 -1;40826 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09307 B11328.33;22560 B11328.90;23058 B11328.38;26691 B11328.68;27169 B11328.39;26887 B11328.83;27227 B11328.40;31060 B11328.69;31223 B11328.41;28938 B11328.91;30621 B11328.46;35643 B11328.72;36946 B11328.47;36898 B11328.85;36979 B11328.48;38050 B11328.73;38094 B11328.49;38502 B11328.92;38596 B11328.54;39331 B11328.76;39422 B11328.55;39502 B11328.87;39593 B11328.56;40081 B11328.77;40186 B11328.57;40403 B11328.93;40458 B11328.62;40576 B11328.80;40617 B11328.63;40651 B11328.89;40688 B11328.64;40750 B11328.81;40826 B11328.65"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1325091) 67108864, degreeTerms% "09304 1;09306 -1;22575 -1;23071 -1;26698 -1;27176 -1;26889 -1;27228 -1;31062 -1;31224 -1;28938 -1;30621 -1;35643 -1;36946 -1;36898 -1;36979 -1;38050 -1;38094 -1;38529 -1;38597 -1;39332 -1;39423 -1;39503 -1;39594 -1;40082 -1;40187 -1;40403 -1;40458 -1;40576 -1;40617 -1;40651 -1;40688 -1;40750 -1;40826 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09306 B11328.33;22575 B11328.94;23071 B11328.42;26698 B11328.70;27176 B11328.43;26889 B11328.84;27228 B11328.44;31062 B11328.71;31224 B11328.45;28938 B11328.91;30621 B11328.46;35643 B11328.72;36946 B11328.47;36898 B11328.85;36979 B11328.48;38050 B11328.73;38094 B11328.49;38529 B11328.95;38597 B11328.58;39332 B11328.78;39423 B11328.59;39503 B11328.88;39594 B11328.60;40082 B11328.79;40187 B11328.61;40403 B11328.93;40458 B11328.62;40576 B11328.80;40617 B11328.63;40651 B11328.89;40688 B11328.64;40750 B11328.81;40826 B11328.65"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09304 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (14437) 67108864, degreeTerms% "09304 1;09305 -1;34738 -1;34822 -1;34971 -1;35327 -1;35200 -1;35379 -1;35938 -1;36072 -1;38502 -1;38596 -1;39331 -1;39422 -1;39502 -1;39593 -1;40081 -1;40186 -1;38529 -1;38597 -1;39332 -1;39423 -1;39503 -1;39594 -1;40082 -1;40187 -1;40403 -1;40458 -1;40576 -1;40617 -1;40651 -1;40688 -1;40750 -1;40826 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09305 B11328.33;34738 B11328.96;34822 B11328.50;34971 B11328.74;35327 B11328.51;35200 B11328.86;35379 B11328.52;35938 B11328.75;36072 B11328.53;38502 B11328.92;38596 B11328.54;39331 B11328.76;39422 B11328.55;39502 B11328.87;39593 B11328.56;40081 B11328.77;40186 B11328.57;38529 B11328.95;38597 B11328.58;39332 B11328.78;39423 B11328.59;39503 B11328.88;39594 B11328.60;40082 B11328.79;40187 B11328.61;40403 B11328.93;40458 B11328.62;40576 B11328.80;40617 B11328.63;40651 B11328.89;40688 B11328.64;40750 B11328.81;40826 B11328.65"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03567 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-898129) 67108864, degreeTerms% "03567 1;03570 -1;09317 -1;11338 -1;11492 -1;11850 -1;13760 -1;15000 -1;15136 -1;15537 -1;13820 -1;15014 -1;15150 -1;15543 -1;15237 -1;15623 -1;15810 -1;15864 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03570 B11328.0;09317 B11328.32;11338 B11328.19;11492 B11328.31;11850 B11328.97;13760 B11328.27;15000 B11328.98;15136 B11328.28;15537 B11328.24;13820 B11328.5;15014 B11328.6;15150 B11328.7;15543 B11328.99;15237 B11328.100;15623 B11328.101;15810 B11328.102;15864 B11328.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03567 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1527935) 67108864, degreeTerms% "03567 1;03579 -1;08504 -1;11338 -1;11285 -1;11850 -1;11362 -1;15000 -1;14916 -1;15537 -1;11383 -1;15014 -1;14923 -1;15543 -1;11870 -1;15623 -1;15583 -1;15864 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03579 B11328.0;08504 B11328.17;11285 B11328.18;11338 B11328.19;11850 B11328.97;11362 B11328.21;14916 B11328.22;15000 B11328.98;15537 B11328.24;11383 B11328.2;14923 B11328.4;15014 B11328.6;15543 B11328.99;11870 B11328.103;15583 B11328.12;15623 B11328.101;15864 B11328.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03567 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-320647) 33554432, degreeTerms% "03567 1;03574 -1;09188 -1;11492 -1;11285 -1;11850 -1;13631 -1;15136 -1;14916 -1;15537 -1;13671 -1;15150 -1;14923 -1;15543 -1;15178 -1;15810 -1;15583 -1;15864 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03574 B11328.0;09188 B11328.30;11285 B11328.18;11492 B11328.31;11850 B11328.97;13631 B11328.26;14916 B11328.22;15136 B11328.28;15537 B11328.24;13671 B11328.3;14923 B11328.4;15150 B11328.7;15543 B11328.99;15178 B11328.104;15583 B11328.12;15810 B11328.102;15864 B11328.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03567 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-104773) 33554432, degreeTerms% "03567 1;03569 -1;09246 -1;13760 -1;11362 -1;15000 -1;13631 -1;15136 -1;14916 -1;15537 -1;11565 -1;15237 -1;11870 -1;15623 -1;15178 -1;15810 -1;15583 -1;15864 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03569 B11328.0;09246 B11328.25;11362 B11328.21;13631 B11328.26;14916 B11328.22;13760 B11328.27;15000 B11328.98;15136 B11328.28;15537 B11328.24;11565 B11328.9;11870 B11328.103;15178 B11328.104;15583 B11328.12;15237 B11328.100;15623 B11328.101;15810 B11328.102;15864 B11328.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03567 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1374607) 33554432, degreeTerms% "03567 1;03568 -1;09333 -1;13820 -1;11383 -1;15014 -1;13671 -1;15150 -1;14923 -1;15543 -1;11565 -1;15237 -1;11870 -1;15623 -1;15178 -1;15810 -1;15583 -1;15864 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03568 B11328.0;09333 B11328.1;11383 B11328.2;13671 B11328.3;14923 B11328.4;13820 B11328.5;15014 B11328.6;15150 B11328.7;15543 B11328.99;11565 B11328.9;11870 B11328.103;15178 B11328.104;15583 B11328.12;15237 B11328.100;15623 B11328.101;15810 B11328.102;15864 B11328.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows11328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11344

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-997651) 33554432, degreeTerms% "09311 1;09317 -1;17888 -1;19792 -1;19832 -1;21061 -1;23063 -1;27178 -1;27224 -1;31225 -1;23072 -1;27180 -1;27226 -1;31226 -1;30626 -1;36957 -1;36978 -1;38097 -1;34823 -1;35328 -1;35378 -1;36074 -1;38598 -1;39424 -1;39591 -1;40188 -1;38599 -1;39425 -1;39592 -1;40189 -1;40459 -1;40618 -1;40688 -1;40827 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09317 B11328.33;17888 B11328.34;19792 B11328.35;19832 B11328.36;21061 B11328.37;23063 B11328.38;27178 B11328.39;27224 B11328.40;31225 B11328.41;23072 B11328.42;27180 B11328.43;27226 B11328.44;31226 B11328.45;30626 B11328.46;36957 B11328.47;36978 B11328.105;38097 B11328.49;34823 B11328.50;35328 B11328.51;35378 B11328.52;36074 B11328.53;38598 B11328.54;39424 B11328.55;39591 B11328.56;40188 B11328.57;38599 B11328.58;39425 B11328.59;39592 B11328.60;40189 B11328.61;40459 B11328.62;40618 B11328.63;40688 B11328.106;40827 B11328.65"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-37831) 16777216, degreeTerms% "09311 1;09316 -1;18898 -1;19792 -1;20980 -1;21061 -1;26700 -1;27178 -1;31063 -1;31225 -1;26702 -1;27180 -1;31065 -1;31226 -1;35657 -1;36957 -1;38052 -1;38097 -1;34974 -1;35328 -1;35940 -1;36074 -1;39333 -1;39424 -1;40083 -1;40188 -1;39334 -1;39425 -1;40084 -1;40189 -1;40577 -1;40618 -1;40751 -1;40827 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09316 B11328.33;18898 B11328.66;19792 B11328.35;20980 B11328.67;21061 B11328.37;26700 B11328.68;27178 B11328.39;31063 B11328.69;31225 B11328.41;26702 B11328.70;27180 B11328.43;31065 B11328.71;31226 B11328.45;35657 B11328.72;36957 B11328.47;38052 B11328.73;38097 B11328.49;34974 B11328.74;35328 B11328.51;35940 B11328.75;36074 B11328.53;39333 B11328.76;39424 B11328.55;40083 B11328.77;40188 B11328.57;39334 B11328.78;39425 B11328.59;40084 B11328.79;40189 B11328.61;40577 B11328.80;40618 B11328.63;40751 B11328.81;40827 B11328.65"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2381379) 67108864, degreeTerms% "09311 1;09315 -1;19336 -1;19832 -1;20980 -1;21061 -1;26878 -1;27224 -1;31063 -1;31225 -1;26885 -1;27226 -1;31065 -1;31226 -1;36890 -1;36978 -1;38052 -1;38097 -1;35196 -1;35378 -1;35940 -1;36074 -1;39500 -1;39591 -1;40083 -1;40188 -1;39501 -1;39592 -1;40084 -1;40189 -1;40651 -1;40688 -1;40751 -1;40827 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09315 B11328.33;19336 B11328.82;19832 B11328.36;20980 B11328.67;21061 B11328.37;26878 B11328.83;27224 B11328.40;31063 B11328.69;31225 B11328.41;26885 B11328.84;27226 B11328.44;31065 B11328.71;31226 B11328.45;36890 B11328.85;36978 B11328.105;38052 B11328.73;38097 B11328.49;35196 B11328.86;35378 B11328.52;35940 B11328.75;36074 B11328.53;39500 B11328.87;39591 B11328.56;40083 B11328.77;40188 B11328.57;39501 B11328.88;39592 B11328.60;40084 B11328.79;40189 B11328.61;40651 B11328.107;40688 B11328.106;40751 B11328.81;40827 B11328.65"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-183525) 8388608, degreeTerms% "09311 1;09314 -1;22567 -1;23063 -1;26700 -1;27178 -1;26878 -1;27224 -1;31063 -1;31225 -1;28945 -1;30626 -1;35657 -1;36957 -1;36890 -1;36978 -1;38052 -1;38097 -1;38516 -1;38598 -1;39333 -1;39424 -1;39500 -1;39591 -1;40083 -1;40188 -1;40404 -1;40459 -1;40577 -1;40618 -1;40651 -1;40688 -1;40751 -1;40827 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09314 B11328.33;22567 B11328.90;23063 B11328.38;26700 B11328.68;27178 B11328.39;26878 B11328.83;27224 B11328.40;31063 B11328.69;31225 B11328.41;28945 B11328.91;30626 B11328.46;35657 B11328.72;36957 B11328.47;36890 B11328.85;36978 B11328.105;38052 B11328.73;38097 B11328.49;38516 B11328.92;38598 B11328.54;39333 B11328.76;39424 B11328.55;39500 B11328.87;39591 B11328.56;40083 B11328.77;40188 B11328.57;40404 B11328.93;40459 B11328.62;40577 B11328.80;40618 B11328.63;40651 B11328.107;40688 B11328.106;40751 B11328.81;40827 B11328.65"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1720613) 33554432, degreeTerms% "09311 1;09313 -1;22576 -1;23072 -1;26702 -1;27180 -1;26885 -1;27226 -1;31065 -1;31226 -1;28945 -1;30626 -1;35657 -1;36957 -1;36890 -1;36978 -1;38052 -1;38097 -1;38530 -1;38599 -1;39334 -1;39425 -1;39501 -1;39592 -1;40084 -1;40189 -1;40404 -1;40459 -1;40577 -1;40618 -1;40651 -1;40688 -1;40751 -1;40827 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09313 B11328.33;22576 B11328.94;23072 B11328.42;26702 B11328.70;27180 B11328.43;26885 B11328.84;27226 B11328.44;31065 B11328.71;31226 B11328.45;28945 B11328.91;30626 B11328.46;35657 B11328.72;36957 B11328.47;36890 B11328.85;36978 B11328.105;38052 B11328.73;38097 B11328.49;38530 B11328.108;38599 B11328.58;39334 B11328.78;39425 B11328.59;39501 B11328.88;39592 B11328.60;40084 B11328.79;40189 B11328.61;40404 B11328.93;40459 B11328.62;40577 B11328.80;40618 B11328.63;40651 B11328.107;40688 B11328.106;40751 B11328.81;40827 B11328.65"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09311 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-981715) 33554432, degreeTerms% "09311 1;09312 -1;34739 -1;34823 -1;34974 -1;35328 -1;35196 -1;35378 -1;35940 -1;36074 -1;38516 -1;38598 -1;39333 -1;39424 -1;39500 -1;39591 -1;40083 -1;40188 -1;38530 -1;38599 -1;39334 -1;39425 -1;39501 -1;39592 -1;40084 -1;40189 -1;40404 -1;40459 -1;40577 -1;40618 -1;40651 -1;40688 -1;40751 -1;40827 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09312 B11328.33;34739 B11328.96;34823 B11328.50;34974 B11328.74;35328 B11328.51;35196 B11328.86;35378 B11328.52;35940 B11328.75;36074 B11328.53;38516 B11328.92;38598 B11328.54;39333 B11328.76;39424 B11328.55;39500 B11328.87;39591 B11328.56;40083 B11328.77;40188 B11328.57;38530 B11328.108;38599 B11328.58;39334 B11328.78;39425 B11328.59;39501 B11328.88;39592 B11328.60;40084 B11328.79;40189 B11328.61;40404 B11328.93;40459 B11328.62;40577 B11328.80;40618 B11328.63;40651 B11328.107;40688 B11328.106;40751 B11328.81;40827 B11328.65"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03521 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-159605) 16777216, degreeTerms% "03521 1;03522 -1;09324 -1;11345 -1;11600 -1;11862 -1;13666 -1;14884 -1;15243 -1;15569 -1;13807 -1;14959 -1;15255 -1;15612 -1;15129 -1;15511 -1;15799 -1;15833 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03522 B11328.0;09324 B11328.1;11345 B11328.2;13666 B11328.3;14884 B11328.4;13807 B11328.5;14959 B11328.6;15129 B11328.7;15511 B11328.8;11600 B11328.9;11862 B11328.10;15243 B11328.11;15569 B11328.12;15255 B11328.13;15612 B11328.14;15799 B11328.109;15833 B11328.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03521 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-406235) 33554432, degreeTerms% "03521 1;03532 -1;08480 -1;11345 -1;11344 -1;11862 -1;11258 -1;14884 -1;14882 -1;15569 -1;11303 -1;14959 -1;14957 -1;15612 -1;11833 -1;15511 -1;15510 -1;15833 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03532 B11328.0;08480 B11328.17;11258 B11328.18;11303 B11328.19;11833 B11328.20;11344 B11328.21;14882 B11328.22;14957 B11328.98;15510 B11328.24;11345 B11328.2;14884 B11328.4;14959 B11328.6;15511 B11328.8;11862 B11328.10;15569 B11328.12;15612 B11328.14;15833 B11328.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03521 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-103541) 16777216, degreeTerms% "03521 1;03523 -1;09322 -1;11600 -1;11344 -1;11862 -1;13663 -1;15243 -1;14882 -1;15569 -1;13804 -1;15255 -1;14957 -1;15612 -1;15127 -1;15799 -1;15510 -1;15833 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03523 B11328.0;09322 B11328.25;11344 B11328.21;13663 B11328.26;14882 B11328.22;13804 B11328.110;14957 B11328.98;15127 B11328.28;15510 B11328.24;11600 B11328.9;11862 B11328.10;15243 B11328.11;15569 B11328.12;15255 B11328.13;15612 B11328.14;15799 B11328.109;15833 B11328.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03521 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-310273) 67108864, degreeTerms% "03521 1;03528 -1;09180 -1;13666 -1;11258 -1;14884 -1;13663 -1;15243 -1;14882 -1;15569 -1;11483 -1;15129 -1;11833 -1;15511 -1;15127 -1;15799 -1;15510 -1;15833 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03528 B11328.0;09180 B11328.30;11258 B11328.18;11483 B11328.31;11833 B11328.20;13663 B11328.26;14882 B11328.22;15127 B11328.28;15510 B11328.24;13666 B11328.3;14884 B11328.4;15129 B11328.7;15511 B11328.8;15243 B11328.11;15569 B11328.12;15799 B11328.109;15833 B11328.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03521 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-237527) 16777216, degreeTerms% "03521 1;03525 -1;09300 -1;13807 -1;11303 -1;14959 -1;13804 -1;15255 -1;14957 -1;15612 -1;11483 -1;15129 -1;11833 -1;15511 -1;15127 -1;15799 -1;15510 -1;15833 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03525 B11328.0;09300 B11328.32;11303 B11328.19;11483 B11328.31;11833 B11328.20;13804 B11328.110;14957 B11328.98;15127 B11328.28;15510 B11328.24;13807 B11328.5;14959 B11328.6;15129 B11328.7;15511 B11328.8;15255 B11328.13;15612 B11328.14;15799 B11328.109;15833 B11328.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-780697) 67108864, degreeTerms% "09318 1;09324 -1;17889 -1;19793 -1;19842 -1;21062 -1;23055 -1;27168 -1;27235 -1;31228 -1;23073 -1;27181 -1;27237 -1;31235 -1;30615 -1;36943 -1;36981 -1;38098 -1;34825 -1;35334 -1;35390 -1;36081 -1;38600 -1;39426 -1;39602 -1;40190 -1;38604 -1;39430 -1;39604 -1;40194 -1;40460 -1;40619 -1;40689 -1;40828 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09324 B11328.33;17889 B11328.34;19793 B11328.35;19842 B11328.36;21062 B11328.37;23055 B11328.38;27168 B11328.39;27235 B11328.40;31228 B11328.41;23073 B11328.42;27181 B11328.43;27237 B11328.44;31235 B11328.45;30615 B11328.46;36943 B11328.47;36981 B11328.105;38098 B11328.49;34825 B11328.50;35334 B11328.51;35390 B11328.52;36081 B11328.53;38600 B11328.54;39426 B11328.55;39602 B11328.56;40190 B11328.57;38604 B11328.58;39430 B11328.59;39604 B11328.60;40194 B11328.61;40460 B11328.62;40619 B11328.63;40689 B11328.64;40828 B11328.65"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-324503) 67108864, degreeTerms% "09318 1;09323 -1;18899 -1;19793 -1;20982 -1;21062 -1;26690 -1;27168 -1;31067 -1;31228 -1;26703 -1;27181 -1;31080 -1;31235 -1;35640 -1;36943 -1;38054 -1;38098 -1;34982 -1;35334 -1;35947 -1;36081 -1;39335 -1;39426 -1;40085 -1;40190 -1;39339 -1;39430 -1;40089 -1;40194 -1;40578 -1;40619 -1;40752 -1;40828 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09323 B11328.33;18899 B11328.66;19793 B11328.35;20982 B11328.67;21062 B11328.37;26690 B11328.68;27168 B11328.39;31067 B11328.69;31228 B11328.41;26703 B11328.70;27181 B11328.43;31080 B11328.71;31235 B11328.45;35640 B11328.72;36943 B11328.47;38054 B11328.73;38098 B11328.49;34982 B11328.74;35334 B11328.51;35947 B11328.75;36081 B11328.53;39335 B11328.76;39426 B11328.55;40085 B11328.77;40190 B11328.57;39339 B11328.78;39430 B11328.59;40089 B11328.79;40194 B11328.61;40578 B11328.80;40619 B11328.63;40752 B11328.81;40828 B11328.65"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-12175) 33554432, degreeTerms% "09318 1;09322 -1;19353 -1;19842 -1;20982 -1;21062 -1;26899 -1;27235 -1;31067 -1;31228 -1;26904 -1;27237 -1;31080 -1;31235 -1;36903 -1;36981 -1;38054 -1;38098 -1;35215 -1;35390 -1;35947 -1;36081 -1;39511 -1;39602 -1;40085 -1;40190 -1;39513 -1;39604 -1;40089 -1;40194 -1;40652 -1;40689 -1;40752 -1;40828 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09322 B11328.33;19353 B11328.111;19842 B11328.36;20982 B11328.67;21062 B11328.37;26899 B11328.83;27235 B11328.40;31067 B11328.69;31228 B11328.41;26904 B11328.84;27237 B11328.44;31080 B11328.71;31235 B11328.45;36903 B11328.85;36981 B11328.105;38054 B11328.73;38098 B11328.49;35215 B11328.112;35390 B11328.52;35947 B11328.75;36081 B11328.53;39511 B11328.87;39602 B11328.56;40085 B11328.77;40190 B11328.57;39513 B11328.88;39604 B11328.60;40089 B11328.79;40194 B11328.61;40652 B11328.89;40689 B11328.64;40752 B11328.81;40828 B11328.65"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-942657) 67108864, degreeTerms% "09318 1;09321 -1;22553 -1;23055 -1;26690 -1;27168 -1;26899 -1;27235 -1;31067 -1;31228 -1;28930 -1;30615 -1;35640 -1;36943 -1;36903 -1;36981 -1;38054 -1;38098 -1;38494 -1;38600 -1;39335 -1;39426 -1;39511 -1;39602 -1;40085 -1;40190 -1;40405 -1;40460 -1;40578 -1;40619 -1;40652 -1;40689 -1;40752 -1;40828 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09321 B11328.33;22553 B11328.90;23055 B11328.38;26690 B11328.68;27168 B11328.39;26899 B11328.83;27235 B11328.40;31067 B11328.69;31228 B11328.41;28930 B11328.91;30615 B11328.46;35640 B11328.72;36943 B11328.47;36903 B11328.85;36981 B11328.105;38054 B11328.73;38098 B11328.49;38494 B11328.92;38600 B11328.54;39335 B11328.76;39426 B11328.55;39511 B11328.87;39602 B11328.56;40085 B11328.77;40190 B11328.57;40405 B11328.93;40460 B11328.62;40578 B11328.80;40619 B11328.63;40652 B11328.89;40689 B11328.64;40752 B11328.81;40828 B11328.65"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-37757) 8388608, degreeTerms% "09318 1;09320 -1;22574 -1;23073 -1;26703 -1;27181 -1;26904 -1;27237 -1;31080 -1;31235 -1;28930 -1;30615 -1;35640 -1;36943 -1;36903 -1;36981 -1;38054 -1;38098 -1;38528 -1;38604 -1;39339 -1;39430 -1;39513 -1;39604 -1;40089 -1;40194 -1;40405 -1;40460 -1;40578 -1;40619 -1;40652 -1;40689 -1;40752 -1;40828 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09320 B11328.33;22574 B11328.113;23073 B11328.42;26703 B11328.70;27181 B11328.43;26904 B11328.84;27237 B11328.44;31080 B11328.71;31235 B11328.45;28930 B11328.91;30615 B11328.46;35640 B11328.72;36943 B11328.47;36903 B11328.85;36981 B11328.105;38054 B11328.73;38098 B11328.49;38528 B11328.95;38604 B11328.58;39339 B11328.78;39430 B11328.59;39513 B11328.88;39604 B11328.60;40089 B11328.79;40194 B11328.61;40405 B11328.93;40460 B11328.62;40578 B11328.80;40619 B11328.63;40652 B11328.89;40689 B11328.64;40752 B11328.81;40828 B11328.65"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11360

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09318 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1564551) 67108864, degreeTerms% "09318 1;09319 -1;34741 -1;34825 -1;34982 -1;35334 -1;35215 -1;35390 -1;35947 -1;36081 -1;38494 -1;38600 -1;39335 -1;39426 -1;39511 -1;39602 -1;40085 -1;40190 -1;38528 -1;38604 -1;39339 -1;39430 -1;39513 -1;39604 -1;40089 -1;40194 -1;40405 -1;40460 -1;40578 -1;40619 -1;40652 -1;40689 -1;40752 -1;40828 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09319 B11328.33;34741 B11328.96;34825 B11328.50;34982 B11328.74;35334 B11328.51;35215 B11328.112;35390 B11328.52;35947 B11328.75;36081 B11328.53;38494 B11328.92;38600 B11328.54;39335 B11328.76;39426 B11328.55;39511 B11328.87;39602 B11328.56;40085 B11328.77;40190 B11328.57;38528 B11328.95;38604 B11328.58;39339 B11328.78;39430 B11328.59;39513 B11328.88;39604 B11328.60;40089 B11328.79;40194 B11328.61;40405 B11328.93;40460 B11328.62;40578 B11328.80;40619 B11328.63;40652 B11328.89;40689 B11328.64;40752 B11328.81;40828 B11328.65"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03537 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1075439) 67108864, degreeTerms% "03537 1;03538 -1;09330 -1;11351 -1;11605 -1;11867 -1;13706 -2;14896 -2;15249 -2;15580 -2;15155 -1;15517 -1;15803 -1;15839 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03538 B11328.0;09330 B11328.1;11351 B11328.2;13706 B11328.3;14896 B11328.4;13706 B11328.5;14896 B11328.6;15155 B11328.7;15517 B11328.8;11605 B11328.9;11867 B11328.10;15249 B11328.11;15580 B11328.12;15249 B11328.13;15580 B11328.14;15803 B11328.15;15839 B11328.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03537 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-478791) 67108864, degreeTerms% "03537 1;03545 -1;08486 -1;11351 -1;11350 -1;11867 -1;11264 -2;14896 -2;14894 -2;15580 -2;11838 -1;15517 -1;15516 -1;15839 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03545 B11328.0;08486 B11328.17;11264 B11328.18;11264 B11328.19;11838 B11328.20;11350 B11328.21;14894 B11328.22;14894 B11328.98;15516 B11328.24;11351 B11328.2;14896 B11328.4;14896 B11328.6;15517 B11328.8;11867 B11328.10;15580 B11328.12;15580 B11328.14;15839 B11328.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03537 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1705963) 67108864, degreeTerms% "03537 1;03539 -1;09328 -1;11605 -1;11350 -1;11867 -1;13703 -2;15249 -2;14894 -2;15580 -2;15153 -1;15803 -1;15516 -1;15839 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03539 B11328.0;09328 B11328.25;11350 B11328.21;13703 B11328.26;14894 B11328.22;13703 B11328.110;14894 B11328.98;15153 B11328.28;15516 B11328.24;11605 B11328.9;11867 B11328.10;15249 B11328.11;15580 B11328.12;15249 B11328.13;15580 B11328.14;15803 B11328.15;15839 B11328.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03537 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-43299) 4194304, degreeTerms% "03537 1;03541 -1;09199 -1;13706 -1;11264 -1;14896 -1;13703 -1;15249 -1;14894 -1;15580 -1;11502 -1;15155 -1;11838 -1;15517 -1;15153 -1;15803 -1;15516 -1;15839 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03541 B11328.114;09199 B11328.30;11264 B11328.18;11502 B11328.31;11838 B11328.20;13703 B11328.26;14894 B11328.22;15153 B11328.28;15516 B11328.24;13706 B11328.3;14896 B11328.4;15155 B11328.7;15517 B11328.8;15249 B11328.11;15580 B11328.12;15803 B11328.15;15839 B11328.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-43299) 4194304, degreeTerms% "03537 1;03541 -1;09199 -1;13706 -1;11264 -1;14896 -1;13703 -1;15249 -1;14894 -1;15580 -1;11502 -1;15155 -1;11838 -1;15517 -1;15153 -1;15803 -1;15516 -1;15839 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09325 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-315195) 67108864, degreeTerms% "09325 1;09330 -1;17890 -1;19794 -1;19843 -1;21063 -1;23059 -2;27170 -2;27236 -2;31230 -2;30618 -1;36944 -1;36982 -1;38099 -1;34826 -1;35335 -1;35391 -1;36082 -1;38601 -2;39427 -2;39603 -2;40191 -2;40461 -1;40620 -1;40690 -1;40829 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09330 B11328.33;17890 B11328.34;19794 B11328.35;19843 B11328.36;21063 B11328.37;23059 B11328.38;27170 B11328.39;27236 B11328.40;31230 B11328.41;23059 B11328.42;27170 B11328.43;27236 B11328.44;31230 B11328.45;30618 B11328.46;36944 B11328.47;36982 B11328.48;38099 B11328.49;34826 B11328.50;35335 B11328.51;35391 B11328.52;36082 B11328.53;38601 B11328.54;39427 B11328.55;39603 B11328.56;40191 B11328.57;38601 B11328.58;39427 B11328.59;39603 B11328.60;40191 B11328.61;40461 B11328.62;40620 B11328.63;40690 B11328.64;40829 B11328.65"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09325 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (129479) 67108864, degreeTerms% "09325 1;09329 -1;18900 -1;19794 -1;20983 -1;21063 -1;26692 -2;27170 -2;31069 -2;31230 -2;35641 -1;36944 -1;38055 -1;38099 -1;34983 -1;35335 -1;35948 -1;36082 -1;39336 -2;39427 -2;40086 -2;40191 -2;40579 -1;40620 -1;40753 -1;40829 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09329 B11328.33;18900 B11328.66;19794 B11328.35;20983 B11328.67;21063 B11328.37;26692 B11328.68;27170 B11328.39;31069 B11328.69;31230 B11328.41;26692 B11328.70;27170 B11328.43;31069 B11328.71;31230 B11328.45;35641 B11328.72;36944 B11328.47;38055 B11328.73;38099 B11328.49;34983 B11328.74;35335 B11328.51;35948 B11328.75;36082 B11328.53;39336 B11328.76;39427 B11328.55;40086 B11328.77;40191 B11328.57;39336 B11328.78;39427 B11328.59;40086 B11328.79;40191 B11328.61;40579 B11328.80;40620 B11328.63;40753 B11328.81;40829 B11328.65"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09325 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-348317) 67108864, degreeTerms% "09325 1;09328 -1;19354 -1;19843 -1;20983 -1;21063 -1;26901 -2;27236 -2;31069 -2;31230 -2;36905 -1;36982 -1;38055 -1;38099 -1;35216 -1;35391 -1;35948 -1;36082 -1;39512 -2;39603 -2;40086 -2;40191 -2;40653 -1;40690 -1;40753 -1;40829 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09328 B11328.33;19354 B11328.111;19843 B11328.36;20983 B11328.67;21063 B11328.37;26901 B11328.83;27236 B11328.40;31069 B11328.69;31230 B11328.41;26901 B11328.84;27236 B11328.44;31069 B11328.71;31230 B11328.45;36905 B11328.85;36982 B11328.48;38055 B11328.73;38099 B11328.49;35216 B11328.112;35391 B11328.52;35948 B11328.75;36082 B11328.53;39512 B11328.87;39603 B11328.56;40086 B11328.77;40191 B11328.57;39512 B11328.88;39603 B11328.60;40086 B11328.79;40191 B11328.61;40653 B11328.89;40690 B11328.64;40753 B11328.81;40829 B11328.65"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09325 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (230075) 67108864, degreeTerms% "09325 1;09327 -1;22559 -1;23059 -1;26692 -1;27170 -1;26901 -1;27236 -1;31069 -1;31230 -1;28933 -1;30618 -1;35641 -1;36944 -1;36905 -1;36982 -1;38055 -1;38099 -1;38500 -1;38601 -1;39336 -1;39427 -1;39512 -1;39603 -1;40086 -1;40191 -1;40406 -1;40461 -1;40579 -1;40620 -1;40653 -1;40690 -1;40753 -1;40829 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09327 B11328.115;22559 B11328.90;23059 B11328.38;26692 B11328.68;27170 B11328.39;26901 B11328.83;27236 B11328.40;31069 B11328.69;31230 B11328.41;28933 B11328.91;30618 B11328.46;35641 B11328.72;36944 B11328.47;36905 B11328.85;36982 B11328.48;38055 B11328.73;38099 B11328.49;38500 B11328.92;38601 B11328.54;39336 B11328.76;39427 B11328.55;39512 B11328.87;39603 B11328.56;40086 B11328.77;40191 B11328.57;40406 B11328.93;40461 B11328.62;40579 B11328.80;40620 B11328.63;40653 B11328.89;40690 B11328.64;40753 B11328.81;40829 B11328.65"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (230075) 67108864, degreeTerms% "09325 1;09327 -1;22559 -1;23059 -1;26692 -1;27170 -1;26901 -1;27236 -1;31069 -1;31230 -1;28933 -1;30618 -1;35641 -1;36944 -1;36905 -1;36982 -1;38055 -1;38099 -1;38500 -1;38601 -1;39336 -1;39427 -1;39512 -1;39603 -1;40086 -1;40191 -1;40406 -1;40461 -1;40579 -1;40620 -1;40653 -1;40690 -1;40753 -1;40829 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09325 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1144713) 67108864, degreeTerms% "09325 1;09326 -1;34742 -1;34826 -1;34983 -1;35335 -1;35216 -1;35391 -1;35948 -1;36082 -1;38500 -2;38601 -2;39336 -2;39427 -2;39512 -2;39603 -2;40086 -2;40191 -2;40406 -1;40461 -1;40579 -1;40620 -1;40653 -1;40690 -1;40753 -1;40829 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09326 B11328.33;34742 B11328.96;34826 B11328.50;34983 B11328.74;35335 B11328.51;35216 B11328.112;35391 B11328.52;35948 B11328.75;36082 B11328.53;38500 B11328.92;38601 B11328.54;39336 B11328.76;39427 B11328.55;39512 B11328.87;39603 B11328.56;40086 B11328.77;40191 B11328.57;38500 B11328.95;38601 B11328.58;39336 B11328.78;39427 B11328.59;39512 B11328.88;39603 B11328.60;40086 B11328.79;40191 B11328.61;40406 B11328.93;40461 B11328.62;40579 B11328.80;40620 B11328.63;40653 B11328.89;40690 B11328.64;40753 B11328.81;40829 B11328.65"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03562 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-900791) 33554432, degreeTerms% "03562 1;03563 -1;09337 -1;11386 -1;11568 -1;11872 -1;13673 -1;14924 -1;15181 -1;15586 -1;13819 -1;15013 -1;15238 -1;15624 -1;15148 -1;15542 -1;15808 -1;15862 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03563 B11328.0;09337 B11328.1;11386 B11328.2;13673 B11328.3;14924 B11328.4;13819 B11328.5;15013 B11328.6;15148 B11328.7;15542 B11328.8;11568 B11328.9;11872 B11328.10;15181 B11328.104;15586 B11328.12;15238 B11328.100;15624 B11328.14;15808 B11328.109;15862 B11328.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03562 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-968311) 67108864, degreeTerms% "03562 1;03577 -1;08502 -1;11386 -1;11364 -1;11872 -1;11283 -1;14924 -1;14915 -1;15586 -1;11335 -1;15013 -1;14997 -1;15624 -1;11848 -1;15542 -1;15534 -1;15862 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03577 B11328.0;08502 B11328.17;11283 B11328.18;11335 B11328.19;11848 B11328.20;11364 B11328.21;14915 B11328.22;14997 B11328.98;15534 B11328.24;11386 B11328.2;14924 B11328.4;15013 B11328.6;15542 B11328.8;11872 B11328.10;15586 B11328.12;15624 B11328.14;15862 B11328.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03562 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (379577) 67108864, degreeTerms% "03562 1;03565 -1;09248 -1;11568 -1;11364 -1;11872 -1;13630 -1;15181 -1;14915 -1;15586 -1;13758 -1;15238 -1;14997 -1;15624 -1;15134 -1;15808 -1;15534 -1;15862 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03565 B11328.0;09248 B11328.25;11364 B11328.21;13630 B11328.26;14915 B11328.22;13758 B11328.27;14997 B11328.98;15134 B11328.28;15534 B11328.24;11568 B11328.9;11872 B11328.10;15181 B11328.104;15586 B11328.12;15238 B11328.100;15624 B11328.14;15808 B11328.109;15862 B11328.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03562 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-88531) 67108864, degreeTerms% "03562 1;03572 -1;09186 -1;13673 -1;11283 -1;14924 -1;13630 -1;15181 -1;14915 -1;15586 -1;11489 -1;15148 -1;11848 -1;15542 -1;15134 -1;15808 -1;15534 -1;15862 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03572 B11328.0;09186 B11328.30;11283 B11328.18;11489 B11328.31;11848 B11328.20;13630 B11328.26;14915 B11328.22;15134 B11328.28;15534 B11328.24;13673 B11328.3;14924 B11328.4;15148 B11328.7;15542 B11328.8;15181 B11328.104;15586 B11328.12;15808 B11328.109;15862 B11328.16"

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

end EN.Certificate.ReplayDegreeRows.Rows11360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11376

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03562 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-104621) 4194304, degreeTerms% "03562 1;03568 -1;09313 -1;13819 -1;11335 -1;15013 -1;13758 -1;15238 -1;14997 -1;15624 -1;11489 -1;15148 -1;11848 -1;15542 -1;15134 -1;15808 -1;15534 -1;15862 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03568 B11328.0;09313 B11328.32;11335 B11328.19;11489 B11328.31;11848 B11328.20;13758 B11328.27;14997 B11328.98;15134 B11328.28;15534 B11328.24;13819 B11328.5;15013 B11328.6;15148 B11328.7;15542 B11328.8;15238 B11328.100;15624 B11328.14;15808 B11328.109;15862 B11328.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1281875) 67108864, degreeTerms% "09331 1;09337 -1;17891 -1;19796 -1;19838 -1;21064 -1;23056 -1;27172 -1;27227 -1;31231 -1;23074 -1;27185 -1;27234 -1;31237 -1;30616 -1;36948 -1;36979 -1;38102 -1;34827 -1;35336 -1;35387 -1;36084 -1;38602 -1;39428 -1;39597 -1;40192 -1;38606 -1;39432 -1;39601 -1;40196 -1;40462 -1;40621 -1;40691 -1;40830 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09337 B11328.33;17891 B11328.34;19796 B11328.35;19838 B11328.36;21064 B11328.37;23056 B11328.38;27172 B11328.39;27227 B11328.116;31231 B11328.41;23074 B11328.42;27185 B11328.43;27234 B11328.117;31237 B11328.45;30616 B11328.46;36948 B11328.47;36979 B11328.105;38102 B11328.49;34827 B11328.50;35336 B11328.51;35387 B11328.52;36084 B11328.53;38602 B11328.54;39428 B11328.55;39597 B11328.56;40192 B11328.57;38606 B11328.58;39432 B11328.59;39601 B11328.60;40196 B11328.61;40462 B11328.62;40621 B11328.63;40691 B11328.106;40830 B11328.65"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-437873) 67108864, degreeTerms% "09331 1;09336 -1;18905 -1;19796 -1;20985 -1;21064 -1;26694 -1;27172 -1;31070 -1;31231 -1;26707 -1;27185 -1;31083 -1;31237 -1;35645 -1;36948 -1;38057 -1;38102 -1;34987 -1;35336 -1;35950 -1;36084 -1;39337 -1;39428 -1;40087 -1;40192 -1;39341 -1;39432 -1;40091 -1;40196 -1;40580 -1;40621 -1;40754 -1;40830 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09336 B11328.33;18905 B11328.66;19796 B11328.35;20985 B11328.67;21064 B11328.37;26694 B11328.68;27172 B11328.39;31070 B11328.69;31231 B11328.41;26707 B11328.70;27185 B11328.43;31083 B11328.71;31237 B11328.45;35645 B11328.72;36948 B11328.47;38057 B11328.73;38102 B11328.49;34987 B11328.74;35336 B11328.51;35950 B11328.75;36084 B11328.53;39337 B11328.76;39428 B11328.55;40087 B11328.77;40192 B11328.57;39341 B11328.78;39432 B11328.59;40091 B11328.79;40196 B11328.61;40580 B11328.80;40621 B11328.63;40754 B11328.81;40830 B11328.65"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (74053) 16777216, degreeTerms% "09331 1;09335 -1;19348 -1;19838 -1;20985 -1;21064 -1;26881 -1;27227 -1;31070 -1;31231 -1;26894 -1;27234 -1;31083 -1;31237 -1;36892 -1;36979 -1;38057 -1;38102 -1;35212 -1;35387 -1;35950 -1;36084 -1;39506 -1;39597 -1;40087 -1;40192 -1;39510 -1;39601 -1;40091 -1;40196 -1;40654 -1;40691 -1;40754 -1;40830 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09335 B11328.33;19348 B11328.82;19838 B11328.36;20985 B11328.67;21064 B11328.37;26881 B11328.83;27227 B11328.116;31070 B11328.69;31231 B11328.41;26894 B11328.84;27234 B11328.117;31083 B11328.71;31237 B11328.45;36892 B11328.85;36979 B11328.105;38057 B11328.73;38102 B11328.49;35212 B11328.86;35387 B11328.52;35950 B11328.75;36084 B11328.53;39506 B11328.87;39597 B11328.56;40087 B11328.77;40192 B11328.57;39510 B11328.88;39601 B11328.60;40091 B11328.79;40196 B11328.61;40654 B11328.107;40691 B11328.106;40754 B11328.81;40830 B11328.65"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1507857) 67108864, degreeTerms% "09331 1;09334 -1;22554 -1;23056 -1;26694 -1;27172 -1;26881 -1;27227 -1;31070 -1;31231 -1;28931 -1;30616 -1;35645 -1;36948 -1;36892 -1;36979 -1;38057 -1;38102 -1;38496 -1;38602 -1;39337 -1;39428 -1;39506 -1;39597 -1;40087 -1;40192 -1;40407 -1;40462 -1;40580 -1;40621 -1;40654 -1;40691 -1;40754 -1;40830 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09334 B11328.33;22554 B11328.90;23056 B11328.38;26694 B11328.68;27172 B11328.39;26881 B11328.83;27227 B11328.116;31070 B11328.69;31231 B11328.41;28931 B11328.91;30616 B11328.46;35645 B11328.72;36948 B11328.47;36892 B11328.85;36979 B11328.105;38057 B11328.73;38102 B11328.49;38496 B11328.92;38602 B11328.54;39337 B11328.76;39428 B11328.55;39506 B11328.87;39597 B11328.56;40087 B11328.77;40192 B11328.57;40407 B11328.93;40462 B11328.62;40580 B11328.80;40621 B11328.63;40654 B11328.107;40691 B11328.106;40754 B11328.81;40830 B11328.65"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2530715) 67108864, degreeTerms% "09331 1;09333 -1;22576 -1;23074 -1;26707 -1;27185 -1;26894 -1;27234 -1;31083 -1;31237 -1;28931 -1;30616 -1;35645 -1;36948 -1;36892 -1;36979 -1;38057 -1;38102 -1;38530 -1;38606 -1;39341 -1;39432 -1;39510 -1;39601 -1;40091 -1;40196 -1;40407 -1;40462 -1;40580 -1;40621 -1;40654 -1;40691 -1;40754 -1;40830 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09333 B11328.33;22576 B11328.113;23074 B11328.42;26707 B11328.70;27185 B11328.43;26894 B11328.84;27234 B11328.117;31083 B11328.71;31237 B11328.45;28931 B11328.91;30616 B11328.46;35645 B11328.72;36948 B11328.47;36892 B11328.85;36979 B11328.105;38057 B11328.73;38102 B11328.49;38530 B11328.95;38606 B11328.58;39341 B11328.78;39432 B11328.59;39510 B11328.88;39601 B11328.60;40091 B11328.79;40196 B11328.61;40407 B11328.93;40462 B11328.62;40580 B11328.80;40621 B11328.63;40654 B11328.107;40691 B11328.106;40754 B11328.81;40830 B11328.65"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09331 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1202649) 33554432, degreeTerms% "09331 1;09332 -1;34743 -1;34827 -1;34987 -1;35336 -1;35212 -1;35387 -1;35950 -1;36084 -1;38496 -1;38602 -1;39337 -1;39428 -1;39506 -1;39597 -1;40087 -1;40192 -1;38530 -1;38606 -1;39341 -1;39432 -1;39510 -1;39601 -1;40091 -1;40196 -1;40407 -1;40462 -1;40580 -1;40621 -1;40654 -1;40691 -1;40754 -1;40830 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09332 B11328.33;34743 B11328.96;34827 B11328.50;34987 B11328.74;35336 B11328.51;35212 B11328.86;35387 B11328.52;35950 B11328.75;36084 B11328.53;38496 B11328.92;38602 B11328.54;39337 B11328.76;39428 B11328.55;39506 B11328.87;39597 B11328.56;40087 B11328.77;40192 B11328.57;38530 B11328.95;38606 B11328.58;39341 B11328.78;39432 B11328.59;39510 B11328.88;39601 B11328.60;40091 B11328.79;40196 B11328.61;40407 B11328.93;40462 B11328.62;40580 B11328.80;40621 B11328.63;40654 B11328.107;40691 B11328.106;40754 B11328.81;40830 B11328.65"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03583 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2630961) 67108864, degreeTerms% "03583 1;03584 -1;09344 -1;11393 -1;11575 -1;11879 -1;13720 -1;14952 -1;15224 -1;15600 -1;13753 -1;14985 -1;15195 -1;15618 -1;15172 -1;15555 -1;15816 -1;15869 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03584 B11328.0;09344 B11328.1;11393 B11328.2;13720 B11328.3;14952 B11328.4;13753 B11328.5;14985 B11328.6;15172 B11328.7;15555 B11328.8;11575 B11328.118;11879 B11328.10;15224 B11328.104;15600 B11328.12;15195 B11328.100;15618 B11328.14;15816 B11328.109;15869 B11328.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03583 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-327961) 67108864, degreeTerms% "03583 1;03598 -1;08509 -1;11393 -1;11371 -1;11879 -1;11296 -1;14952 -1;14936 -1;15600 -1;11322 -1;14985 -1;14976 -1;15618 -1;11854 -1;15555 -1;15547 -1;15869 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03598 B11328.0;08509 B11328.17;11296 B11328.18;11322 B11328.19;11854 B11328.20;11371 B11328.21;14936 B11328.22;14976 B11328.98;15547 B11328.24;11393 B11328.2;14952 B11328.4;14985 B11328.6;15555 B11328.8;11879 B11328.10;15600 B11328.12;15618 B11328.14;15869 B11328.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03583 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1337807) 67108864, degreeTerms% "03583 1;03586 -1;09255 -1;11575 -1;11371 -1;11879 -1;13689 -1;15224 -1;14936 -1;15600 -1;13651 -1;15195 -1;14976 -1;15618 -1;15159 -1;15816 -1;15547 -1;15869 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03586 B11328.0;09255 B11328.119;11371 B11328.21;13689 B11328.26;14936 B11328.22;13651 B11328.110;14976 B11328.98;15159 B11328.28;15547 B11328.24;11575 B11328.118;11879 B11328.10;15224 B11328.104;15600 B11328.12;15195 B11328.100;15618 B11328.14;15816 B11328.109;15869 B11328.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03583 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (33379) 4194304, degreeTerms% "03583 1;03593 -1;09212 -1;13720 -1;11296 -1;14952 -1;13689 -1;15224 -1;14936 -1;15600 -1;11507 -1;15172 -1;11854 -1;15555 -1;15159 -1;15816 -1;15547 -1;15869 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03593 B11328.0;09212 B11328.30;11296 B11328.18;11507 B11328.31;11854 B11328.20;13689 B11328.26;14936 B11328.22;15159 B11328.28;15547 B11328.24;13720 B11328.3;14952 B11328.4;15172 B11328.7;15555 B11328.8;15224 B11328.104;15600 B11328.12;15816 B11328.109;15869 B11328.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03583 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1135759) 67108864, degreeTerms% "03583 1;03589 -1;09239 -1;13753 -1;11322 -1;14985 -1;13651 -1;15195 -1;14976 -1;15618 -1;11507 -1;15172 -1;11854 -1;15555 -1;15159 -1;15816 -1;15547 -1;15869 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03589 B11328.0;09239 B11328.32;11322 B11328.19;11507 B11328.31;11854 B11328.20;13651 B11328.110;14976 B11328.98;15159 B11328.28;15547 B11328.24;13753 B11328.5;14985 B11328.6;15172 B11328.7;15555 B11328.8;15195 B11328.100;15618 B11328.14;15816 B11328.109;15869 B11328.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1597529) 67108864, degreeTerms% "09338 1;09344 -1;17892 -1;19797 -1;19839 -1;21065 -1;23060 -1;27174 -1;27232 -1;31233 -1;23064 -1;27183 -1;27229 -1;31236 -1;30619 -1;36950 -1;36980 -1;38103 -1;34828 -1;35337 -1;35388 -1;36085 -1;38603 -1;39429 -1;39600 -1;40193 -1;38605 -1;39431 -1;39598 -1;40195 -1;40463 -1;40622 -1;40692 -1;40831 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09344 B11328.33;17892 B11328.34;19797 B11328.35;19839 B11328.120;21065 B11328.37;23060 B11328.38;27174 B11328.39;27232 B11328.116;31233 B11328.41;23064 B11328.42;27183 B11328.43;27229 B11328.117;31236 B11328.45;30619 B11328.46;36950 B11328.47;36980 B11328.121;38103 B11328.49;34828 B11328.50;35337 B11328.51;35388 B11328.122;36085 B11328.53;38603 B11328.54;39429 B11328.55;39600 B11328.56;40193 B11328.57;38605 B11328.58;39431 B11328.59;39598 B11328.60;40195 B11328.61;40463 B11328.62;40622 B11328.63;40692 B11328.123;40831 B11328.65"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-303567) 67108864, degreeTerms% "09338 1;09343 -1;18906 -1;19797 -1;20986 -1;21065 -1;26696 -1;27174 -1;31072 -1;31233 -1;26705 -1;27183 -1;31081 -1;31236 -1;35647 -1;36950 -1;38058 -1;38103 -1;34988 -1;35337 -1;35951 -1;36085 -1;39338 -1;39429 -1;40088 -1;40193 -1;39340 -1;39431 -1;40090 -1;40195 -1;40581 -1;40622 -1;40755 -1;40831 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09343 B11328.33;18906 B11328.66;19797 B11328.35;20986 B11328.67;21065 B11328.37;26696 B11328.68;27174 B11328.39;31072 B11328.69;31233 B11328.41;26705 B11328.70;27183 B11328.43;31081 B11328.71;31236 B11328.45;35647 B11328.72;36950 B11328.47;38058 B11328.73;38103 B11328.49;34988 B11328.74;35337 B11328.51;35951 B11328.75;36085 B11328.53;39338 B11328.76;39429 B11328.55;40088 B11328.77;40193 B11328.57;39340 B11328.78;39431 B11328.59;40090 B11328.79;40195 B11328.61;40581 B11328.80;40622 B11328.63;40755 B11328.81;40831 B11328.65"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1376685) 67108864, degreeTerms% "09338 1;09342 -1;19349 -1;19839 -1;20986 -1;21065 -1;26892 -1;27232 -1;31072 -1;31233 -1;26883 -1;27229 -1;31081 -1;31236 -1;36894 -1;36980 -1;38058 -1;38103 -1;35213 -1;35388 -1;35951 -1;36085 -1;39509 -1;39600 -1;40088 -1;40193 -1;39507 -1;39598 -1;40090 -1;40195 -1;40655 -1;40692 -1;40755 -1;40831 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09342 B11328.33;19349 B11328.124;19839 B11328.120;20986 B11328.67;21065 B11328.37;26892 B11328.83;27232 B11328.116;31072 B11328.69;31233 B11328.41;26883 B11328.84;27229 B11328.117;31081 B11328.71;31236 B11328.45;36894 B11328.125;36980 B11328.121;38058 B11328.73;38103 B11328.49;35213 B11328.126;35388 B11328.122;35951 B11328.75;36085 B11328.53;39509 B11328.87;39600 B11328.56;40088 B11328.77;40193 B11328.57;39507 B11328.88;39598 B11328.60;40090 B11328.79;40195 B11328.61;40655 B11328.127;40692 B11328.123;40755 B11328.81;40831 B11328.65"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09338 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-341835) 16777216, degreeTerms% "09338 1;09341 -1;22561 -1;23060 -1;26696 -1;27174 -1;26892 -1;27232 -1;31072 -1;31233 -1;28934 -1;30619 -1;35647 -1;36950 -1;36894 -1;36980 -1;38058 -1;38103 -1;38504 -1;38603 -1;39338 -1;39429 -1;39509 -1;39600 -1;40088 -1;40193 -1;40408 -1;40463 -1;40581 -1;40622 -1;40655 -1;40692 -1;40755 -1;40831 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09341 B11328.33;22561 B11328.90;23060 B11328.38;26696 B11328.68;27174 B11328.39;26892 B11328.83;27232 B11328.116;31072 B11328.69;31233 B11328.41;28934 B11328.91;30619 B11328.46;35647 B11328.72;36950 B11328.47;36894 B11328.125;36980 B11328.121;38058 B11328.73;38103 B11328.49;38504 B11328.92;38603 B11328.54;39338 B11328.76;39429 B11328.55;39509 B11328.87;39600 B11328.56;40088 B11328.77;40193 B11328.57;40408 B11328.93;40463 B11328.62;40581 B11328.80;40622 B11328.63;40655 B11328.127;40692 B11328.123;40755 B11328.81;40831 B11328.65"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11376
end
