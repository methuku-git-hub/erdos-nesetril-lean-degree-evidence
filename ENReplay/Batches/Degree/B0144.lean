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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09216
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import ENReplay.Keys.P015
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09216

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07749 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1093603) 33554432, degreeTerms% "07749 1;07751 -1;20033 -1;20275 -1;20486 -1;20690 -1;23697 -1;23844 -1;23965 -1;24026 -1;29699 -2;29820 -2;29988 -2;30079 -2;33529 -2;33685 -2;34038 -2;34220 -2;36140 -1;36182 -1;36251 -1;36301 -1;36394 -1;36432 -1;36497 -1;36569 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07751 B09216.0;20033 B09216.1;20275 B09216.2;20486 B09216.3;20690 B09216.4;23697 B09216.5;23844 B09216.6;23965 B09216.7;24026 B09216.8;29699 B09216.9;29820 B09216.10;29988 B09216.11;30079 B09216.12;33529 B09216.13;33685 B09216.14;34038 B09216.15;34220 B09216.16;29699 B09216.17;29820 B09216.18;29988 B09216.19;30079 B09216.20;33529 B09216.21;33685 B09216.22;34038 B09216.23;34220 B09216.24;36140 B09216.25;36182 B09216.26;36251 B09216.27;36301 B09216.28;36394 B09216.29;36432 B09216.30;36497 B09216.31;36569 B09216.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07749 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (463131) 33554432, degreeTerms% "07749 1;07750 -1;24773 -1;24996 -1;25380 -1;25499 -1;27804 -1;28003 -1;29224 -1;29524 -1;29699 -1;29820 -1;29988 -1;30079 -1;33529 -1;33685 -1;34038 -1;34220 -1;33118 -1;35060 -1;35258 -1;35360 -1;35761 -1;35791 -1;36005 -1;36052 -1;36140 -1;36182 -1;36251 -1;36301 -1;36394 -1;36432 -1;36497 -1;36569 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07750 B09216.33;24773 B09216.34;24996 B09216.35;25380 B09216.36;25499 B09216.37;27804 B09216.38;28003 B09216.39;29224 B09216.40;29524 B09216.41;29699 B09216.9;29820 B09216.10;29988 B09216.11;30079 B09216.12;33529 B09216.13;33685 B09216.14;34038 B09216.15;34220 B09216.16;33118 B09216.42;35060 B09216.43;35258 B09216.44;35360 B09216.45;35761 B09216.46;35791 B09216.47;36005 B09216.48;36052 B09216.49;36140 B09216.25;36182 B09216.26;36251 B09216.27;36301 B09216.28;36394 B09216.29;36432 B09216.30;36497 B09216.31;36569 B09216.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (463131) 33554432, degreeTerms% "07749 1;07750 -1;24773 -1;24996 -1;25380 -1;25499 -1;27804 -1;28003 -1;29224 -1;29524 -1;29699 -1;29820 -1;29988 -1;30079 -1;33529 -1;33685 -1;34038 -1;34220 -1;33118 -1;35060 -1;35258 -1;35360 -1;35761 -1;35791 -1;36005 -1;36052 -1;36140 -1;36182 -1;36251 -1;36301 -1;36394 -1;36432 -1;36497 -1;36569 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07755 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-185907) 4194304, degreeTerms% "07755 1;07761 -1;17174 -1;17575 -1;19960 -1;20568 -1;20278 -1;20692 -1;23846 -1;24027 -1;24988 -1;25491 -1;27979 -1;29515 -1;29822 -1;30081 -1;33686 -1;34221 -1;24998 -1;25500 -1;27996 -1;29525 -1;29824 -1;30082 -1;33687 -1;34222 -1;35061 -1;35361 -1;35792 -1;36053 -1;36183 -1;36302 -1;36433 -1;36570 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07761 B09216.0;17174 B09216.50;17575 B09216.51;19960 B09216.52;20568 B09216.53;20278 B09216.2;20692 B09216.4;23846 B09216.6;24027 B09216.8;24988 B09216.35;25491 B09216.37;27979 B09216.39;29515 B09216.41;29822 B09216.10;30081 B09216.12;33686 B09216.14;34221 B09216.16;24998 B09216.54;25500 B09216.55;27996 B09216.56;29525 B09216.57;29824 B09216.18;30082 B09216.20;33687 B09216.22;34222 B09216.24;35061 B09216.43;35361 B09216.45;35792 B09216.47;36053 B09216.49;36183 B09216.26;36302 B09216.28;36433 B09216.30;36570 B09216.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07755 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3062729) 67108864, degreeTerms% "07755 1;07760 -1;17346 -1;17575 -1;20423 -1;20568 -1;20488 -1;20692 -1;23966 -1;24027 -1;25373 -1;25491 -1;29215 -1;29515 -1;29990 -1;30081 -1;34039 -1;34221 -1;25381 -1;25500 -1;29225 -1;29525 -1;29991 -1;30082 -1;34040 -1;34222 -1;35259 -1;35361 -1;36006 -1;36053 -1;36253 -1;36302 -1;36498 -1;36570 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07760 B09216.0;17346 B09216.58;17575 B09216.51;20423 B09216.59;20568 B09216.53;20488 B09216.3;20692 B09216.4;23966 B09216.7;24027 B09216.8;25373 B09216.36;25491 B09216.37;29215 B09216.40;29515 B09216.41;29990 B09216.11;30081 B09216.12;34039 B09216.15;34221 B09216.16;25381 B09216.60;25500 B09216.55;29225 B09216.61;29525 B09216.57;29991 B09216.19;30082 B09216.20;34040 B09216.23;34222 B09216.24;35259 B09216.44;35361 B09216.45;36006 B09216.48;36053 B09216.49;36253 B09216.27;36302 B09216.28;36498 B09216.31;36570 B09216.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07755 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-525159) 33554432, degreeTerms% "07755 1;07759 -1;19010 -1;19960 -1;20423 -1;20568 -1;23698 -1;23846 -1;23966 -1;24027 -1;27790 -1;27979 -1;29215 -1;29515 -1;33530 -1;33686 -1;34039 -1;34221 -1;27798 -1;27996 -1;29225 -1;29525 -1;33531 -1;33687 -1;34040 -1;34222 -1;35762 -1;35792 -1;36006 -1;36053 -1;36395 -1;36433 -1;36498 -1;36570 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07759 B09216.0;19010 B09216.62;19960 B09216.52;20423 B09216.59;20568 B09216.53;23698 B09216.5;23846 B09216.6;23966 B09216.7;24027 B09216.8;27790 B09216.38;27979 B09216.39;29215 B09216.40;29515 B09216.41;33530 B09216.13;33686 B09216.14;34039 B09216.15;34221 B09216.16;27798 B09216.63;27996 B09216.56;29225 B09216.61;29525 B09216.57;33531 B09216.21;33687 B09216.22;34040 B09216.23;34222 B09216.24;35762 B09216.46;35792 B09216.47;36006 B09216.48;36053 B09216.49;36395 B09216.29;36433 B09216.30;36498 B09216.31;36570 B09216.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07755 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1782703) 67108864, degreeTerms% "07755 1;07758 -1;20035 -1;20278 -1;20488 -1;20692 -1;23698 -1;23846 -1;23966 -1;24027 -1;29700 -1;29822 -1;29990 -1;30081 -1;33530 -1;33686 -1;34039 -1;34221 -1;29702 -1;29824 -1;29991 -1;30082 -1;33531 -1;33687 -1;34040 -1;34222 -1;36142 -1;36183 -1;36253 -1;36302 -1;36395 -1;36433 -1;36498 -1;36570 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07758 B09216.0;20035 B09216.1;20278 B09216.2;20488 B09216.3;20692 B09216.4;23698 B09216.5;23846 B09216.6;23966 B09216.7;24027 B09216.8;29700 B09216.9;29822 B09216.10;29990 B09216.11;30081 B09216.12;33530 B09216.13;33686 B09216.14;34039 B09216.15;34221 B09216.16;29702 B09216.17;29824 B09216.18;29991 B09216.19;30082 B09216.20;33531 B09216.21;33687 B09216.22;34040 B09216.23;34222 B09216.24;36142 B09216.25;36183 B09216.26;36253 B09216.27;36302 B09216.28;36395 B09216.29;36433 B09216.30;36498 B09216.31;36570 B09216.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07755 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2389725) 67108864, degreeTerms% "07755 1;07757 -1;24758 -1;24988 -1;25373 -1;25491 -1;27790 -1;27979 -1;29215 -1;29515 -1;29700 -1;29822 -1;29990 -1;30081 -1;33530 -1;33686 -1;34039 -1;34221 -1;33094 -1;35061 -1;35259 -1;35361 -1;35762 -1;35792 -1;36006 -1;36053 -1;36142 -1;36183 -1;36253 -1;36302 -1;36395 -1;36433 -1;36498 -1;36570 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07757 B09216.0;24758 B09216.34;24988 B09216.35;25373 B09216.36;25491 B09216.37;27790 B09216.38;27979 B09216.39;29215 B09216.40;29515 B09216.41;29700 B09216.9;29822 B09216.10;29990 B09216.11;30081 B09216.12;33530 B09216.13;33686 B09216.14;34039 B09216.15;34221 B09216.16;33094 B09216.42;35061 B09216.43;35259 B09216.44;35361 B09216.45;35762 B09216.46;35792 B09216.47;36006 B09216.48;36053 B09216.49;36142 B09216.25;36183 B09216.26;36253 B09216.27;36302 B09216.28;36395 B09216.29;36433 B09216.30;36498 B09216.31;36570 B09216.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07755 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1620895) 67108864, degreeTerms% "07755 1;07756 -1;24774 -1;24998 -1;25381 -1;25500 -1;27798 -1;27996 -1;29225 -1;29525 -1;29702 -1;29824 -1;29991 -1;30082 -1;33531 -1;33687 -1;34040 -1;34222 -1;33094 -1;35061 -1;35259 -1;35361 -1;35762 -1;35792 -1;36006 -1;36053 -1;36142 -1;36183 -1;36253 -1;36302 -1;36395 -1;36433 -1;36498 -1;36570 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07756 B09216.0;24774 B09216.64;24998 B09216.54;25381 B09216.60;25500 B09216.55;27798 B09216.63;27996 B09216.56;29225 B09216.61;29525 B09216.57;29702 B09216.17;29824 B09216.18;29991 B09216.19;30082 B09216.20;33531 B09216.21;33687 B09216.22;34040 B09216.23;34222 B09216.24;33094 B09216.42;35061 B09216.43;35259 B09216.44;35361 B09216.45;35762 B09216.46;35792 B09216.47;36006 B09216.48;36053 B09216.49;36142 B09216.25;36183 B09216.26;36253 B09216.27;36302 B09216.28;36395 B09216.29;36433 B09216.30;36498 B09216.31;36570 B09216.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07762 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1731285) 33554432, degreeTerms% "07762 1;07767 -1;17176 -1;17576 -1;19967 -1;20569 -1;20279 -1;20693 -1;23847 -1;24028 -1;25000 -2;25501 -2;28004 -2;29526 -2;29826 -2;30084 -2;33688 -2;34224 -2;35062 -1;35363 -1;35795 -1;36057 -1;36186 -1;36306 -1;36436 -1;36571 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07767 B09216.0;17176 B09216.50;17576 B09216.51;19967 B09216.52;20569 B09216.53;20279 B09216.2;20693 B09216.4;23847 B09216.6;24028 B09216.8;25000 B09216.35;25501 B09216.37;28004 B09216.39;29526 B09216.41;29826 B09216.10;30084 B09216.12;33688 B09216.14;34224 B09216.16;25000 B09216.54;25501 B09216.55;28004 B09216.56;29526 B09216.57;29826 B09216.18;30084 B09216.20;33688 B09216.22;34224 B09216.24;35062 B09216.43;35363 B09216.45;35795 B09216.47;36057 B09216.49;36186 B09216.26;36306 B09216.28;36436 B09216.30;36571 B09216.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07762 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-7034713) 67108864, degreeTerms% "07762 1;07766 -1;17325 -1;17576 -1;20418 -1;20569 -1;20466 -1;20693 -1;23960 -1;24028 -1;25376 -2;25501 -2;29226 -2;29526 -2;29993 -2;30084 -2;34042 -2;34224 -2;35261 -1;35363 -1;36008 -1;36057 -1;36255 -1;36306 -1;36499 -1;36571 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07766 B09216.0;17325 B09216.58;17576 B09216.51;20418 B09216.65;20569 B09216.53;20466 B09216.3;20693 B09216.4;23960 B09216.66;24028 B09216.8;25376 B09216.67;25501 B09216.37;29226 B09216.40;29526 B09216.41;29993 B09216.11;30084 B09216.12;34042 B09216.15;34224 B09216.16;25376 B09216.68;25501 B09216.55;29226 B09216.61;29526 B09216.57;29993 B09216.19;30084 B09216.20;34042 B09216.23;34224 B09216.24;35261 B09216.44;35363 B09216.45;36008 B09216.48;36057 B09216.49;36255 B09216.27;36306 B09216.28;36499 B09216.31;36571 B09216.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07762 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (3237517) 67108864, degreeTerms% "07762 1;07765 -1;18997 -1;19967 -1;20418 -1;20569 -1;23699 -1;23847 -1;23960 -1;24028 -1;27793 -2;28004 -2;29226 -2;29526 -2;33532 -2;33688 -2;34042 -2;34224 -2;35763 -1;35795 -1;36008 -1;36057 -1;36398 -1;36436 -1;36499 -1;36571 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07765 B09216.0;18997 B09216.62;19967 B09216.52;20418 B09216.65;20569 B09216.53;23699 B09216.5;23847 B09216.6;23960 B09216.66;24028 B09216.8;27793 B09216.69;28004 B09216.39;29226 B09216.40;29526 B09216.41;33532 B09216.13;33688 B09216.14;34042 B09216.15;34224 B09216.16;27793 B09216.70;28004 B09216.56;29226 B09216.61;29526 B09216.57;33532 B09216.21;33688 B09216.22;34042 B09216.23;34224 B09216.24;35763 B09216.46;35795 B09216.47;36008 B09216.48;36057 B09216.49;36398 B09216.29;36436 B09216.30;36499 B09216.31;36571 B09216.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07762 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (287439) 67108864, degreeTerms% "07762 1;07764 -1;20036 -1;20279 -1;20466 -1;20693 -1;23699 -1;23847 -1;23960 -1;24028 -1;29704 -2;29826 -2;29993 -2;30084 -2;33532 -2;33688 -2;34042 -2;34224 -2;36143 -1;36186 -1;36255 -1;36306 -1;36398 -1;36436 -1;36499 -1;36571 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07764 B09216.0;20036 B09216.1;20279 B09216.2;20466 B09216.3;20693 B09216.4;23699 B09216.5;23847 B09216.6;23960 B09216.66;24028 B09216.8;29704 B09216.9;29826 B09216.10;29993 B09216.11;30084 B09216.12;33532 B09216.13;33688 B09216.14;34042 B09216.15;34224 B09216.16;29704 B09216.17;29826 B09216.18;29993 B09216.19;30084 B09216.20;33532 B09216.21;33688 B09216.22;34042 B09216.23;34224 B09216.24;36143 B09216.25;36186 B09216.26;36255 B09216.27;36306 B09216.28;36398 B09216.29;36436 B09216.30;36499 B09216.31;36571 B09216.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07762 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-620145) 33554432, degreeTerms% "07762 1;07763 -1;24776 -1;25000 -1;25376 -1;25501 -1;27793 -1;28004 -1;29226 -1;29526 -1;29704 -1;29826 -1;29993 -1;30084 -1;33532 -1;33688 -1;34042 -1;34224 -1;33117 -1;35062 -1;35261 -1;35363 -1;35763 -1;35795 -1;36008 -1;36057 -1;36143 -1;36186 -1;36255 -1;36306 -1;36398 -1;36436 -1;36499 -1;36571 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07763 B09216.33;24776 B09216.34;25000 B09216.35;25376 B09216.67;25501 B09216.37;27793 B09216.69;28004 B09216.39;29226 B09216.40;29526 B09216.41;29704 B09216.9;29826 B09216.10;29993 B09216.11;30084 B09216.12;33532 B09216.13;33688 B09216.14;34042 B09216.15;34224 B09216.16;33117 B09216.42;35062 B09216.43;35261 B09216.44;35363 B09216.45;35763 B09216.46;35795 B09216.47;36008 B09216.48;36057 B09216.49;36143 B09216.25;36186 B09216.26;36255 B09216.27;36306 B09216.28;36398 B09216.29;36436 B09216.30;36499 B09216.31;36571 B09216.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-620145) 33554432, degreeTerms% "07762 1;07763 -1;24776 -1;25000 -1;25376 -1;25501 -1;27793 -1;28004 -1;29226 -1;29526 -1;29704 -1;29826 -1;29993 -1;30084 -1;33532 -1;33688 -1;34042 -1;34224 -1;33117 -1;35062 -1;35261 -1;35363 -1;35763 -1;35795 -1;36008 -1;36057 -1;36143 -1;36186 -1;36255 -1;36306 -1;36398 -1;36436 -1;36499 -1;36571 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07768 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-11179) 1048576, degreeTerms% "07768 1;07774 -1;17177 -1;17577 -1;19970 -1;20571 -1;20280 -1;20694 -1;23848 -1;24029 -1;24999 -1;25502 -1;28007 -1;29528 -1;29825 -1;30085 -1;33689 -1;34225 -1;25001 -1;25503 -1;28008 -1;29529 -1;29827 -1;30086 -1;33690 -1;34226 -1;35063 -1;35364 -1;35796 -1;36058 -1;36187 -1;36307 -1;36437 -1;36572 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07774 B09216.0;17177 B09216.50;17577 B09216.51;19970 B09216.52;20571 B09216.53;20280 B09216.2;20694 B09216.4;23848 B09216.6;24029 B09216.8;24999 B09216.35;25502 B09216.37;28007 B09216.39;29528 B09216.41;29825 B09216.10;30085 B09216.12;33689 B09216.14;34225 B09216.16;25001 B09216.54;25503 B09216.55;28008 B09216.56;29529 B09216.57;29827 B09216.18;30086 B09216.20;33690 B09216.22;34226 B09216.24;35063 B09216.43;35364 B09216.45;35796 B09216.47;36058 B09216.49;36187 B09216.26;36307 B09216.28;36437 B09216.30;36572 B09216.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09232

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07768 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (2791049) 33554432, degreeTerms% "07768 1;07773 -1;17332 -1;17577 -1;20425 -1;20571 -1;20480 -1;20694 -1;23968 -1;24029 -1;25368 -1;25502 -1;29228 -1;29528 -1;29994 -1;30085 -1;34043 -1;34225 -1;25383 -1;25503 -1;29229 -1;29529 -1;29995 -1;30086 -1;34044 -1;34226 -1;35262 -1;35364 -1;36009 -1;36058 -1;36256 -1;36307 -1;36500 -1;36572 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07773 B09216.0;17332 B09216.58;17577 B09216.51;20425 B09216.59;20571 B09216.53;20480 B09216.3;20694 B09216.4;23968 B09216.7;24029 B09216.8;25368 B09216.67;25502 B09216.37;29228 B09216.40;29528 B09216.41;29994 B09216.11;30085 B09216.12;34043 B09216.15;34225 B09216.16;25383 B09216.60;25503 B09216.55;29229 B09216.61;29529 B09216.57;29995 B09216.19;30086 B09216.20;34044 B09216.23;34226 B09216.24;35262 B09216.44;35364 B09216.45;36009 B09216.48;36058 B09216.49;36256 B09216.27;36307 B09216.28;36500 B09216.31;36572 B09216.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07768 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1775523) 33554432, degreeTerms% "07768 1;07772 -1;19014 -1;19970 -1;20425 -1;20571 -1;23700 -1;23848 -1;23968 -1;24029 -1;27806 -1;28007 -1;29228 -1;29528 -1;33533 -1;33689 -1;34043 -1;34225 -1;27807 -1;28008 -1;29229 -1;29529 -1;33534 -1;33690 -1;34044 -1;34226 -1;35764 -1;35796 -1;36009 -1;36058 -1;36399 -1;36437 -1;36500 -1;36572 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07772 B09216.0;19014 B09216.62;19970 B09216.52;20425 B09216.59;20571 B09216.53;23700 B09216.5;23848 B09216.6;23968 B09216.7;24029 B09216.8;27806 B09216.38;28007 B09216.39;29228 B09216.40;29528 B09216.41;33533 B09216.13;33689 B09216.14;34043 B09216.15;34225 B09216.16;27807 B09216.63;28008 B09216.56;29229 B09216.61;29529 B09216.57;33534 B09216.21;33690 B09216.22;34044 B09216.23;34226 B09216.24;35764 B09216.46;35796 B09216.47;36009 B09216.48;36058 B09216.49;36399 B09216.29;36437 B09216.30;36500 B09216.31;36572 B09216.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07768 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2769037) 67108864, degreeTerms% "07768 1;07771 -1;20037 -1;20280 -1;20480 -1;20694 -1;23700 -1;23848 -1;23968 -1;24029 -1;29703 -1;29825 -1;29994 -1;30085 -1;33533 -1;33689 -1;34043 -1;34225 -1;29705 -1;29827 -1;29995 -1;30086 -1;33534 -1;33690 -1;34044 -1;34226 -1;36144 -1;36187 -1;36256 -1;36307 -1;36399 -1;36437 -1;36500 -1;36572 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07771 B09216.0;20037 B09216.1;20280 B09216.2;20480 B09216.3;20694 B09216.4;23700 B09216.5;23848 B09216.6;23968 B09216.7;24029 B09216.8;29703 B09216.9;29825 B09216.10;29994 B09216.11;30085 B09216.12;33533 B09216.13;33689 B09216.14;34043 B09216.15;34225 B09216.16;29705 B09216.17;29827 B09216.18;29995 B09216.19;30086 B09216.20;33534 B09216.21;33690 B09216.22;34044 B09216.23;34226 B09216.24;36144 B09216.25;36187 B09216.26;36256 B09216.27;36307 B09216.28;36399 B09216.29;36437 B09216.30;36500 B09216.31;36572 B09216.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07768 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5160781) 67108864, degreeTerms% "07768 1;07770 -1;24775 -1;24999 -1;25368 -1;25502 -1;27806 -1;28007 -1;29228 -1;29528 -1;29703 -1;29825 -1;29994 -1;30085 -1;33533 -1;33689 -1;34043 -1;34225 -1;33102 -1;35063 -1;35262 -1;35364 -1;35764 -1;35796 -1;36009 -1;36058 -1;36144 -1;36187 -1;36256 -1;36307 -1;36399 -1;36437 -1;36500 -1;36572 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07770 B09216.0;24775 B09216.34;24999 B09216.35;25368 B09216.67;25502 B09216.37;27806 B09216.38;28007 B09216.39;29228 B09216.40;29528 B09216.41;29703 B09216.9;29825 B09216.10;29994 B09216.11;30085 B09216.12;33533 B09216.13;33689 B09216.14;34043 B09216.15;34225 B09216.16;33102 B09216.42;35063 B09216.43;35262 B09216.44;35364 B09216.45;35764 B09216.46;35796 B09216.47;36009 B09216.48;36058 B09216.49;36144 B09216.25;36187 B09216.26;36256 B09216.27;36307 B09216.28;36399 B09216.29;36437 B09216.30;36500 B09216.31;36572 B09216.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07768 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2506841) 33554432, degreeTerms% "07768 1;07769 -1;24777 -1;25001 -1;25383 -1;25503 -1;27807 -1;28008 -1;29229 -1;29529 -1;29705 -1;29827 -1;29995 -1;30086 -1;33534 -1;33690 -1;34044 -1;34226 -1;33102 -1;35063 -1;35262 -1;35364 -1;35764 -1;35796 -1;36009 -1;36058 -1;36144 -1;36187 -1;36256 -1;36307 -1;36399 -1;36437 -1;36500 -1;36572 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07769 B09216.0;24777 B09216.64;25001 B09216.54;25383 B09216.60;25503 B09216.55;27807 B09216.63;28008 B09216.56;29229 B09216.61;29529 B09216.57;29705 B09216.17;29827 B09216.18;29995 B09216.19;30086 B09216.20;33534 B09216.21;33690 B09216.22;34044 B09216.23;34226 B09216.24;33102 B09216.42;35063 B09216.43;35262 B09216.44;35364 B09216.45;35764 B09216.46;35796 B09216.47;36009 B09216.48;36058 B09216.49;36144 B09216.25;36187 B09216.26;36256 B09216.27;36307 B09216.28;36399 B09216.29;36437 B09216.30;36500 B09216.31;36572 B09216.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07775 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (236129) 67108864, degreeTerms% "07775 1;07780 -1;17178 -1;17578 -1;19968 -1;20573 -1;20281 -1;20695 -1;23849 -1;24031 -1;25003 -2;25504 -2;28006 -2;29531 -2;29829 -2;30089 -2;33694 -2;34230 -2;35065 -1;35366 -1;35797 -1;36059 -1;36188 -1;36308 -1;36438 -1;36573 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07780 B09216.0;17178 B09216.50;17578 B09216.51;19968 B09216.52;20573 B09216.53;20281 B09216.2;20695 B09216.4;23849 B09216.6;24031 B09216.8;25003 B09216.35;25504 B09216.37;28006 B09216.39;29531 B09216.41;29829 B09216.10;30089 B09216.12;33694 B09216.14;34230 B09216.16;25003 B09216.54;25504 B09216.55;28006 B09216.56;29531 B09216.57;29829 B09216.18;30089 B09216.20;33694 B09216.22;34230 B09216.24;35065 B09216.43;35366 B09216.45;35797 B09216.47;36059 B09216.49;36188 B09216.26;36308 B09216.28;36438 B09216.30;36573 B09216.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07775 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2898737) 67108864, degreeTerms% "07775 1;07779 -1;17347 -1;17578 -1;20427 -1;20573 -1;20489 -1;20695 -1;23970 -1;24031 -1;25384 -2;25504 -2;29231 -2;29531 -2;29998 -2;30089 -2;34048 -2;34230 -2;35264 -1;35366 -1;36010 -1;36059 -1;36259 -1;36308 -1;36501 -1;36573 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07779 B09216.0;17347 B09216.58;17578 B09216.51;20427 B09216.59;20573 B09216.53;20489 B09216.3;20695 B09216.4;23970 B09216.7;24031 B09216.8;25384 B09216.36;25504 B09216.37;29231 B09216.40;29531 B09216.41;29998 B09216.11;30089 B09216.12;34048 B09216.15;34230 B09216.16;25384 B09216.60;25504 B09216.55;29231 B09216.61;29531 B09216.57;29998 B09216.19;30089 B09216.20;34048 B09216.23;34230 B09216.24;35264 B09216.44;35366 B09216.45;36010 B09216.48;36059 B09216.49;36259 B09216.27;36308 B09216.28;36501 B09216.31;36573 B09216.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07775 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (280403) 33554432, degreeTerms% "07775 1;07778 -1;19002 -1;19968 -1;20427 -1;20573 -1;23701 -1;23849 -1;23970 -1;24031 -1;27805 -2;28006 -2;29231 -2;29531 -2;33538 -2;33694 -2;34048 -2;34230 -2;35765 -1;35797 -1;36010 -1;36059 -1;36400 -1;36438 -1;36501 -1;36573 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07778 B09216.0;19002 B09216.62;19968 B09216.52;20427 B09216.59;20573 B09216.53;23701 B09216.5;23849 B09216.6;23970 B09216.7;24031 B09216.8;27805 B09216.38;28006 B09216.39;29231 B09216.40;29531 B09216.41;33538 B09216.13;33694 B09216.14;34048 B09216.15;34230 B09216.16;27805 B09216.63;28006 B09216.56;29231 B09216.61;29531 B09216.57;33538 B09216.21;33694 B09216.22;34048 B09216.23;34230 B09216.24;35765 B09216.71;35797 B09216.47;36010 B09216.48;36059 B09216.49;36400 B09216.29;36438 B09216.30;36501 B09216.31;36573 B09216.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07775 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-461407) 33554432, degreeTerms% "07775 1;07777 -1;20038 -1;20281 -1;20489 -1;20695 -1;23701 -1;23849 -1;23970 -1;24031 -1;29707 -2;29829 -2;29998 -2;30089 -2;33538 -2;33694 -2;34048 -2;34230 -2;36147 -1;36188 -1;36259 -1;36308 -1;36400 -1;36438 -1;36501 -1;36573 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07777 B09216.0;20038 B09216.1;20281 B09216.2;20489 B09216.3;20695 B09216.4;23701 B09216.5;23849 B09216.6;23970 B09216.7;24031 B09216.8;29707 B09216.9;29829 B09216.10;29998 B09216.11;30089 B09216.12;33538 B09216.13;33694 B09216.14;34048 B09216.15;34230 B09216.16;29707 B09216.17;29829 B09216.18;29998 B09216.19;30089 B09216.20;33538 B09216.21;33694 B09216.22;34048 B09216.23;34230 B09216.24;36147 B09216.25;36188 B09216.26;36259 B09216.27;36308 B09216.28;36400 B09216.29;36438 B09216.30;36501 B09216.31;36573 B09216.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07775 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (582285) 67108864, degreeTerms% "07775 1;07776 -1;24779 -1;25003 -1;25384 -1;25504 -1;27805 -1;28006 -1;29231 -1;29531 -1;29707 -1;29829 -1;29998 -1;30089 -1;33538 -1;33694 -1;34048 -1;34230 -1;33115 -1;35065 -1;35264 -1;35366 -1;35765 -1;35797 -1;36010 -1;36059 -1;36147 -1;36188 -1;36259 -1;36308 -1;36400 -1;36438 -1;36501 -1;36573 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07776 B09216.33;24779 B09216.34;25003 B09216.35;25384 B09216.36;25504 B09216.37;27805 B09216.38;28006 B09216.39;29231 B09216.40;29531 B09216.41;29707 B09216.9;29829 B09216.10;29998 B09216.11;30089 B09216.12;33538 B09216.13;33694 B09216.14;34048 B09216.15;34230 B09216.16;33115 B09216.42;35065 B09216.43;35264 B09216.44;35366 B09216.45;35765 B09216.71;35797 B09216.47;36010 B09216.48;36059 B09216.49;36147 B09216.25;36188 B09216.26;36259 B09216.27;36308 B09216.28;36400 B09216.29;36438 B09216.30;36501 B09216.31;36573 B09216.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (582285) 67108864, degreeTerms% "07775 1;07776 -1;24779 -1;25003 -1;25384 -1;25504 -1;27805 -1;28006 -1;29231 -1;29531 -1;29707 -1;29829 -1;29998 -1;30089 -1;33538 -1;33694 -1;34048 -1;34230 -1;33115 -1;35065 -1;35264 -1;35366 -1;35765 -1;35797 -1;36010 -1;36059 -1;36147 -1;36188 -1;36259 -1;36308 -1;36400 -1;36438 -1;36501 -1;36573 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07781 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-554867) 16777216, degreeTerms% "07781 1;07787 -1;17179 -1;17579 -1;19958 -1;20574 -1;20296 -1;20704 -1;23852 -1;24032 -1;24986 -1;25489 -1;27976 -1;29514 -1;29831 -1;30100 -1;33695 -1;34231 -1;25004 -1;25506 -1;27995 -1;29533 -1;29840 -1;30109 -1;33704 -1;34241 -1;35066 -1;35367 -1;35798 -1;36060 -1;36189 -1;36309 -1;36439 -1;36574 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07787 B09216.0;17179 B09216.50;17579 B09216.51;19958 B09216.52;20574 B09216.53;20296 B09216.2;20704 B09216.4;23852 B09216.6;24032 B09216.8;24986 B09216.35;25489 B09216.37;27976 B09216.39;29514 B09216.41;29831 B09216.10;30100 B09216.12;33695 B09216.14;34231 B09216.16;25004 B09216.72;25506 B09216.55;27995 B09216.56;29533 B09216.57;29840 B09216.18;30109 B09216.20;33704 B09216.22;34241 B09216.24;35066 B09216.43;35367 B09216.45;35798 B09216.47;36060 B09216.49;36189 B09216.26;36309 B09216.28;36439 B09216.30;36574 B09216.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07781 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1319951) 67108864, degreeTerms% "07781 1;07786 -1;17348 -1;17579 -1;20428 -1;20574 -1;20495 -1;20704 -1;23972 -1;24032 -1;25372 -1;25489 -1;29214 -1;29514 -1;30008 -1;30100 -1;34049 -1;34231 -1;25386 -1;25506 -1;29233 -1;29533 -1;30015 -1;30109 -1;34059 -1;34241 -1;35265 -1;35367 -1;36011 -1;36060 -1;36260 -1;36309 -1;36502 -1;36574 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07786 B09216.0;17348 B09216.58;17579 B09216.51;20428 B09216.59;20574 B09216.53;20495 B09216.3;20704 B09216.4;23972 B09216.7;24032 B09216.8;25372 B09216.36;25489 B09216.37;29214 B09216.40;29514 B09216.41;30008 B09216.11;30100 B09216.12;34049 B09216.15;34231 B09216.16;25386 B09216.60;25506 B09216.55;29233 B09216.61;29533 B09216.57;30015 B09216.19;30109 B09216.20;34059 B09216.23;34241 B09216.24;35265 B09216.44;35367 B09216.45;36011 B09216.48;36060 B09216.49;36260 B09216.27;36309 B09216.28;36502 B09216.31;36574 B09216.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07781 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (449781) 67108864, degreeTerms% "07781 1;07785 -1;19008 -1;19958 -1;20428 -1;20574 -1;23704 -1;23852 -1;23972 -1;24032 -1;27788 -1;27976 -1;29214 -1;29514 -1;33539 -1;33695 -1;34049 -1;34231 -1;27797 -1;27995 -1;29233 -1;29533 -1;33548 -1;33704 -1;34059 -1;34241 -1;35766 -1;35798 -1;36011 -1;36060 -1;36401 -1;36439 -1;36502 -1;36574 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07785 B09216.0;19008 B09216.62;19958 B09216.52;20428 B09216.59;20574 B09216.53;23704 B09216.5;23852 B09216.6;23972 B09216.7;24032 B09216.8;27788 B09216.38;27976 B09216.39;29214 B09216.40;29514 B09216.41;33539 B09216.13;33695 B09216.14;34049 B09216.15;34231 B09216.16;27797 B09216.63;27995 B09216.56;29233 B09216.61;29533 B09216.57;33548 B09216.21;33704 B09216.22;34059 B09216.23;34241 B09216.24;35766 B09216.46;35798 B09216.47;36011 B09216.48;36060 B09216.49;36401 B09216.29;36439 B09216.30;36502 B09216.31;36574 B09216.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07781 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1081263) 16777216, degreeTerms% "07781 1;07784 -1;20046 -1;20296 -1;20495 -1;20704 -1;23704 -1;23852 -1;23972 -1;24032 -1;29709 -1;29831 -1;30008 -1;30100 -1;33539 -1;33695 -1;34049 -1;34231 -1;29726 -1;29840 -1;30015 -1;30109 -1;33548 -1;33704 -1;34059 -1;34241 -1;36148 -1;36189 -1;36260 -1;36309 -1;36401 -1;36439 -1;36502 -1;36574 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07784 B09216.0;20046 B09216.1;20296 B09216.2;20495 B09216.3;20704 B09216.4;23704 B09216.5;23852 B09216.6;23972 B09216.7;24032 B09216.8;29709 B09216.9;29831 B09216.10;30008 B09216.11;30100 B09216.12;33539 B09216.13;33695 B09216.14;34049 B09216.15;34231 B09216.16;29726 B09216.17;29840 B09216.18;30015 B09216.19;30109 B09216.20;33548 B09216.21;33704 B09216.22;34059 B09216.23;34241 B09216.24;36148 B09216.25;36189 B09216.26;36260 B09216.27;36309 B09216.28;36401 B09216.29;36439 B09216.30;36502 B09216.31;36574 B09216.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07781 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1386157) 67108864, degreeTerms% "07781 1;07783 -1;24756 -1;24986 -1;25372 -1;25489 -1;27788 -1;27976 -1;29214 -1;29514 -1;29709 -1;29831 -1;30008 -1;30100 -1;33539 -1;33695 -1;34049 -1;34231 -1;33085 -1;35066 -1;35265 -1;35367 -1;35766 -1;35798 -1;36011 -1;36060 -1;36148 -1;36189 -1;36260 -1;36309 -1;36401 -1;36439 -1;36502 -1;36574 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07783 B09216.0;24756 B09216.34;24986 B09216.35;25372 B09216.36;25489 B09216.37;27788 B09216.38;27976 B09216.39;29214 B09216.40;29514 B09216.41;29709 B09216.9;29831 B09216.10;30008 B09216.11;30100 B09216.12;33539 B09216.13;33695 B09216.14;34049 B09216.15;34231 B09216.16;33085 B09216.42;35066 B09216.43;35265 B09216.44;35367 B09216.45;35766 B09216.46;35798 B09216.47;36011 B09216.48;36060 B09216.49;36148 B09216.25;36189 B09216.26;36260 B09216.27;36309 B09216.28;36401 B09216.29;36439 B09216.30;36502 B09216.31;36574 B09216.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09248

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07781 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (37513) 2097152, degreeTerms% "07781 1;07782 -1;24780 -1;25004 -1;25386 -1;25506 -1;27797 -1;27995 -1;29233 -1;29533 -1;29726 -1;29840 -1;30015 -1;30109 -1;33548 -1;33704 -1;34059 -1;34241 -1;33085 -1;35066 -1;35265 -1;35367 -1;35766 -1;35798 -1;36011 -1;36060 -1;36148 -1;36189 -1;36260 -1;36309 -1;36401 -1;36439 -1;36502 -1;36574 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07782 B09216.0;24780 B09216.64;25004 B09216.72;25386 B09216.60;25506 B09216.55;27797 B09216.63;27995 B09216.56;29233 B09216.61;29533 B09216.57;29726 B09216.17;29840 B09216.18;30015 B09216.19;30109 B09216.20;33548 B09216.21;33704 B09216.22;34059 B09216.23;34241 B09216.24;33085 B09216.42;35066 B09216.43;35265 B09216.44;35367 B09216.45;35766 B09216.46;35798 B09216.47;36011 B09216.48;36060 B09216.49;36148 B09216.25;36189 B09216.26;36260 B09216.27;36309 B09216.28;36401 B09216.29;36439 B09216.30;36502 B09216.31;36574 B09216.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07788 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-435317) 67108864, degreeTerms% "07788 1;07793 -1;17180 -1;17580 -1;19959 -1;20575 -1;20297 -1;20705 -1;23853 -1;24033 -1;24990 -2;25492 -2;27978 -2;29516 -2;29833 -2;30101 -2;33696 -2;34232 -2;35067 -1;35368 -1;35799 -1;36061 -1;36190 -1;36310 -1;36440 -1;36575 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07793 B09216.0;17180 B09216.50;17580 B09216.51;19959 B09216.52;20575 B09216.53;20297 B09216.2;20705 B09216.4;23853 B09216.6;24033 B09216.8;24990 B09216.35;25492 B09216.37;27978 B09216.39;29516 B09216.41;29833 B09216.10;30101 B09216.12;33696 B09216.14;34232 B09216.16;24990 B09216.54;25492 B09216.55;27978 B09216.56;29516 B09216.57;29833 B09216.18;30101 B09216.20;33696 B09216.22;34232 B09216.24;35067 B09216.43;35368 B09216.45;35799 B09216.47;36061 B09216.49;36190 B09216.26;36310 B09216.28;36440 B09216.30;36575 B09216.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07788 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (355737) 8388608, degreeTerms% "07788 1;07792 -1;17349 -1;17580 -1;20429 -1;20575 -1;20496 -1;20705 -1;23973 -1;24033 -1;25374 -2;25492 -2;29216 -2;29516 -2;30009 -2;30101 -2;34050 -2;34232 -2;35266 -1;35368 -1;36012 -1;36061 -1;36261 -1;36310 -1;36503 -1;36575 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07792 B09216.0;17349 B09216.58;17580 B09216.51;20429 B09216.59;20575 B09216.53;20496 B09216.3;20705 B09216.4;23973 B09216.7;24033 B09216.8;25374 B09216.36;25492 B09216.37;29216 B09216.40;29516 B09216.41;30009 B09216.11;30101 B09216.12;34050 B09216.15;34232 B09216.16;25374 B09216.60;25492 B09216.55;29216 B09216.61;29516 B09216.57;30009 B09216.19;30101 B09216.20;34050 B09216.23;34232 B09216.24;35266 B09216.44;35368 B09216.45;36012 B09216.48;36061 B09216.49;36261 B09216.27;36310 B09216.28;36503 B09216.31;36575 B09216.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07788 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-416457) 16777216, degreeTerms% "07788 1;07791 -1;19009 -1;19959 -1;20429 -1;20575 -1;23705 -1;23853 -1;23973 -1;24033 -1;27789 -2;27978 -2;29216 -2;29516 -2;33540 -2;33696 -2;34050 -2;34232 -2;35767 -1;35799 -1;36012 -1;36061 -1;36402 -1;36440 -1;36503 -1;36575 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07791 B09216.0;19009 B09216.62;19959 B09216.52;20429 B09216.59;20575 B09216.53;23705 B09216.5;23853 B09216.6;23973 B09216.7;24033 B09216.8;27789 B09216.38;27978 B09216.39;29216 B09216.40;29516 B09216.41;33540 B09216.13;33696 B09216.14;34050 B09216.15;34232 B09216.16;27789 B09216.63;27978 B09216.56;29216 B09216.61;29516 B09216.57;33540 B09216.21;33696 B09216.22;34050 B09216.23;34232 B09216.24;35767 B09216.46;35799 B09216.47;36012 B09216.48;36061 B09216.49;36402 B09216.29;36440 B09216.30;36503 B09216.31;36575 B09216.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07788 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5745061) 67108864, degreeTerms% "07788 1;07790 -1;20047 -1;20297 -1;20496 -1;20705 -1;23705 -1;23853 -1;23973 -1;24033 -1;29711 -2;29833 -2;30009 -2;30101 -2;33540 -2;33696 -2;34050 -2;34232 -2;36149 -1;36190 -1;36261 -1;36310 -1;36402 -1;36440 -1;36503 -1;36575 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07790 B09216.0;20047 B09216.1;20297 B09216.2;20496 B09216.3;20705 B09216.4;23705 B09216.5;23853 B09216.6;23973 B09216.7;24033 B09216.8;29711 B09216.9;29833 B09216.10;30009 B09216.11;30101 B09216.12;33540 B09216.13;33696 B09216.14;34050 B09216.15;34232 B09216.16;29711 B09216.17;29833 B09216.18;30009 B09216.19;30101 B09216.20;33540 B09216.21;33696 B09216.22;34050 B09216.23;34232 B09216.24;36149 B09216.25;36190 B09216.26;36261 B09216.27;36310 B09216.28;36402 B09216.29;36440 B09216.30;36503 B09216.31;36575 B09216.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07788 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (27479) 8388608, degreeTerms% "07788 1;07789 -1;24759 -1;24990 -1;25374 -1;25492 -1;27789 -1;27978 -1;29216 -1;29516 -1;29711 -1;29833 -1;30009 -1;30101 -1;33540 -1;33696 -1;34050 -1;34232 -1;33088 -1;35067 -1;35266 -1;35368 -1;35767 -1;35799 -1;36012 -1;36061 -1;36149 -1;36190 -1;36261 -1;36310 -1;36402 -1;36440 -1;36503 -1;36575 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07789 B09216.33;24759 B09216.34;24990 B09216.35;25374 B09216.36;25492 B09216.37;27789 B09216.38;27978 B09216.39;29216 B09216.40;29516 B09216.41;29711 B09216.9;29833 B09216.10;30009 B09216.11;30101 B09216.12;33540 B09216.13;33696 B09216.14;34050 B09216.15;34232 B09216.16;33088 B09216.42;35067 B09216.43;35266 B09216.44;35368 B09216.45;35767 B09216.46;35799 B09216.47;36012 B09216.48;36061 B09216.49;36149 B09216.25;36190 B09216.26;36261 B09216.27;36310 B09216.28;36402 B09216.29;36440 B09216.30;36503 B09216.31;36575 B09216.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (27479) 8388608, degreeTerms% "07788 1;07789 -1;24759 -1;24990 -1;25374 -1;25492 -1;27789 -1;27978 -1;29216 -1;29516 -1;29711 -1;29833 -1;30009 -1;30101 -1;33540 -1;33696 -1;34050 -1;34232 -1;33088 -1;35067 -1;35266 -1;35368 -1;35767 -1;35799 -1;36012 -1;36061 -1;36149 -1;36190 -1;36261 -1;36310 -1;36402 -1;36440 -1;36503 -1;36575 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07794 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (627257) 33554432, degreeTerms% "07794 1;07800 -1;17182 -1;17581 -1;19961 -1;20576 -1;20298 -1;20706 -1;23854 -1;24034 -1;24992 -1;25493 -1;27980 -1;29517 -1;29835 -1;30103 -1;33697 -1;34234 -1;25005 -1;25507 -1;27997 -1;29534 -1;29841 -1;30111 -1;33705 -1;34243 -1;35068 -1;35370 -1;35803 -1;36066 -1;36194 -1;36315 -1;36443 -1;36576 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07800 B09216.0;17182 B09216.50;17581 B09216.51;19961 B09216.52;20576 B09216.53;20298 B09216.2;20706 B09216.4;23854 B09216.6;24034 B09216.8;24992 B09216.35;25493 B09216.37;27980 B09216.39;29517 B09216.41;29835 B09216.10;30103 B09216.12;33697 B09216.14;34234 B09216.16;25005 B09216.72;25507 B09216.55;27997 B09216.56;29534 B09216.57;29841 B09216.73;30111 B09216.20;33705 B09216.22;34243 B09216.24;35068 B09216.43;35370 B09216.45;35803 B09216.47;36066 B09216.49;36194 B09216.26;36315 B09216.28;36443 B09216.30;36576 B09216.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07794 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-597325) 67108864, degreeTerms% "07794 1;07799 -1;17326 -1;17581 -1;20419 -1;20576 -1;20468 -1;20706 -1;23961 -1;24034 -1;25375 -1;25493 -1;29217 -1;29517 -1;30010 -1;30103 -1;34052 -1;34234 -1;25377 -1;25507 -1;29234 -1;29534 -1;30011 -1;30111 -1;34061 -1;34243 -1;35268 -1;35370 -1;36014 -1;36066 -1;36263 -1;36315 -1;36504 -1;36576 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07799 B09216.0;17326 B09216.58;17581 B09216.51;20419 B09216.65;20576 B09216.53;20468 B09216.3;20706 B09216.4;23961 B09216.66;24034 B09216.8;25375 B09216.36;25493 B09216.37;29217 B09216.40;29517 B09216.41;30010 B09216.11;30103 B09216.12;34052 B09216.15;34234 B09216.16;25377 B09216.68;25507 B09216.55;29234 B09216.61;29534 B09216.57;30011 B09216.74;30111 B09216.20;34061 B09216.23;34243 B09216.24;35268 B09216.44;35370 B09216.45;36014 B09216.48;36066 B09216.49;36263 B09216.27;36315 B09216.28;36504 B09216.31;36576 B09216.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07794 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (4170155) 67108864, degreeTerms% "07794 1;07798 -1;18996 -1;19961 -1;20419 -1;20576 -1;23706 -1;23854 -1;23961 -1;24034 -1;27791 -1;27980 -1;29217 -1;29517 -1;33541 -1;33697 -1;34052 -1;34234 -1;27792 -1;27997 -1;29234 -1;29534 -1;33549 -1;33705 -1;34061 -1;34243 -1;35768 -1;35803 -1;36014 -1;36066 -1;36405 -1;36443 -1;36504 -1;36576 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07798 B09216.0;18996 B09216.62;19961 B09216.52;20419 B09216.65;20576 B09216.53;23706 B09216.5;23854 B09216.6;23961 B09216.66;24034 B09216.8;27791 B09216.38;27980 B09216.39;29217 B09216.40;29517 B09216.41;33541 B09216.13;33697 B09216.14;34052 B09216.15;34234 B09216.16;27792 B09216.70;27997 B09216.56;29234 B09216.61;29534 B09216.57;33549 B09216.21;33705 B09216.22;34061 B09216.23;34243 B09216.24;35768 B09216.71;35803 B09216.47;36014 B09216.48;36066 B09216.49;36405 B09216.29;36443 B09216.30;36504 B09216.31;36576 B09216.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07794 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3503079) 33554432, degreeTerms% "07794 1;07797 -1;20048 -1;20298 -1;20468 -1;20706 -1;23706 -1;23854 -1;23961 -1;24034 -1;29713 -1;29835 -1;30010 -1;30103 -1;33541 -1;33697 -1;34052 -1;34234 -1;29728 -1;29841 -1;30011 -1;30111 -1;33549 -1;33705 -1;34061 -1;34243 -1;36150 -1;36194 -1;36263 -1;36315 -1;36405 -1;36443 -1;36504 -1;36576 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07797 B09216.0;20048 B09216.1;20298 B09216.2;20468 B09216.3;20706 B09216.4;23706 B09216.5;23854 B09216.6;23961 B09216.66;24034 B09216.8;29713 B09216.9;29835 B09216.10;30010 B09216.11;30103 B09216.12;33541 B09216.13;33697 B09216.14;34052 B09216.15;34234 B09216.16;29728 B09216.17;29841 B09216.73;30011 B09216.74;30111 B09216.20;33549 B09216.21;33705 B09216.22;34061 B09216.23;34243 B09216.24;36150 B09216.25;36194 B09216.26;36263 B09216.27;36315 B09216.28;36405 B09216.29;36443 B09216.30;36504 B09216.31;36576 B09216.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07794 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (166225) 8388608, degreeTerms% "07794 1;07796 -1;24761 -1;24992 -1;25375 -1;25493 -1;27791 -1;27980 -1;29217 -1;29517 -1;29713 -1;29835 -1;30010 -1;30103 -1;33541 -1;33697 -1;34052 -1;34234 -1;33093 -1;35068 -1;35268 -1;35370 -1;35768 -1;35803 -1;36014 -1;36066 -1;36150 -1;36194 -1;36263 -1;36315 -1;36405 -1;36443 -1;36504 -1;36576 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07796 B09216.0;24761 B09216.34;24992 B09216.35;25375 B09216.36;25493 B09216.37;27791 B09216.38;27980 B09216.39;29217 B09216.40;29517 B09216.41;29713 B09216.9;29835 B09216.10;30010 B09216.11;30103 B09216.12;33541 B09216.13;33697 B09216.14;34052 B09216.15;34234 B09216.16;33093 B09216.42;35068 B09216.43;35268 B09216.44;35370 B09216.45;35768 B09216.71;35803 B09216.47;36014 B09216.48;36066 B09216.49;36150 B09216.25;36194 B09216.26;36263 B09216.27;36315 B09216.28;36405 B09216.29;36443 B09216.30;36504 B09216.31;36576 B09216.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07794 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (448339) 8388608, degreeTerms% "07794 1;07795 -1;24782 -1;25005 -1;25377 -1;25507 -1;27792 -1;27997 -1;29234 -1;29534 -1;29728 -1;29841 -1;30011 -1;30111 -1;33549 -1;33705 -1;34061 -1;34243 -1;33093 -1;35068 -1;35268 -1;35370 -1;35768 -1;35803 -1;36014 -1;36066 -1;36150 -1;36194 -1;36263 -1;36315 -1;36405 -1;36443 -1;36504 -1;36576 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07795 B09216.0;24782 B09216.64;25005 B09216.72;25377 B09216.68;25507 B09216.55;27792 B09216.70;27997 B09216.56;29234 B09216.61;29534 B09216.57;29728 B09216.17;29841 B09216.73;30011 B09216.74;30111 B09216.20;33549 B09216.21;33705 B09216.22;34061 B09216.23;34243 B09216.24;33093 B09216.42;35068 B09216.43;35268 B09216.44;35370 B09216.45;35768 B09216.71;35803 B09216.47;36014 B09216.48;36066 B09216.49;36150 B09216.25;36194 B09216.26;36263 B09216.27;36315 B09216.28;36405 B09216.29;36443 B09216.30;36504 B09216.31;36576 B09216.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07801 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (268301) 16777216, degreeTerms% "07801 1;07807 -1;17183 -1;17582 -1;19963 -1;20578 -1;20299 -1;20707 -1;23855 -1;24035 -1;24991 -1;25494 -1;27983 -1;29519 -1;29834 -1;30104 -1;33698 -1;34235 -1;25006 -1;25509 -1;28001 -1;29537 -1;29842 -1;30113 -1;33707 -1;34245 -1;35069 -1;35371 -1;35804 -1;36067 -1;36195 -1;36316 -1;36444 -1;36577 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07807 B09216.0;17183 B09216.50;17582 B09216.51;19963 B09216.52;20578 B09216.53;20299 B09216.2;20707 B09216.4;23855 B09216.6;24035 B09216.8;24991 B09216.35;25494 B09216.37;27983 B09216.39;29519 B09216.41;29834 B09216.10;30104 B09216.12;33698 B09216.14;34235 B09216.16;25006 B09216.72;25509 B09216.55;28001 B09216.56;29537 B09216.57;29842 B09216.18;30113 B09216.20;33707 B09216.22;34245 B09216.24;35069 B09216.43;35371 B09216.45;35804 B09216.47;36067 B09216.49;36195 B09216.26;36316 B09216.28;36444 B09216.30;36577 B09216.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07801 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2480893) 67108864, degreeTerms% "07801 1;07806 -1;17333 -1;17582 -1;20430 -1;20578 -1;20482 -1;20707 -1;23974 -1;24035 -1;25366 -1;25494 -1;29219 -1;29519 -1;30002 -1;30104 -1;34053 -1;34235 -1;25387 -1;25509 -1;29237 -1;29537 -1;30016 -1;30113 -1;34063 -1;34245 -1;35269 -1;35371 -1;36015 -1;36067 -1;36264 -1;36316 -1;36505 -1;36577 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07806 B09216.0;17333 B09216.58;17582 B09216.51;20430 B09216.59;20578 B09216.53;20482 B09216.3;20707 B09216.4;23974 B09216.7;24035 B09216.8;25366 B09216.67;25494 B09216.37;29219 B09216.40;29519 B09216.41;30002 B09216.75;30104 B09216.12;34053 B09216.15;34235 B09216.16;25387 B09216.60;25509 B09216.55;29237 B09216.61;29537 B09216.57;30016 B09216.19;30113 B09216.20;34063 B09216.23;34245 B09216.24;35269 B09216.44;35371 B09216.45;36015 B09216.48;36067 B09216.49;36264 B09216.27;36316 B09216.28;36505 B09216.31;36577 B09216.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07801 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (68655) 33554432, degreeTerms% "07801 1;07805 -1;19011 -1;19963 -1;20430 -1;20578 -1;23707 -1;23855 -1;23974 -1;24035 -1;27794 -1;27983 -1;29219 -1;29519 -1;33542 -1;33698 -1;34053 -1;34235 -1;27802 -1;28001 -1;29237 -1;29537 -1;33551 -1;33707 -1;34063 -1;34245 -1;35769 -1;35804 -1;36015 -1;36067 -1;36406 -1;36444 -1;36505 -1;36577 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07805 B09216.0;19011 B09216.62;19963 B09216.52;20430 B09216.59;20578 B09216.53;23707 B09216.5;23855 B09216.6;23974 B09216.7;24035 B09216.8;27794 B09216.38;27983 B09216.39;29219 B09216.40;29519 B09216.41;33542 B09216.13;33698 B09216.14;34053 B09216.15;34235 B09216.16;27802 B09216.63;28001 B09216.56;29237 B09216.61;29537 B09216.57;33551 B09216.21;33707 B09216.22;34063 B09216.23;34245 B09216.24;35769 B09216.46;35804 B09216.47;36015 B09216.48;36067 B09216.49;36406 B09216.29;36444 B09216.30;36505 B09216.31;36577 B09216.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09264

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07801 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4001933) 67108864, degreeTerms% "07801 1;07804 -1;20049 -1;20299 -1;20482 -1;20707 -1;23707 -1;23855 -1;23974 -1;24035 -1;29712 -1;29834 -1;30002 -1;30104 -1;33542 -1;33698 -1;34053 -1;34235 -1;29729 -1;29842 -1;30016 -1;30113 -1;33551 -1;33707 -1;34063 -1;34245 -1;36151 -1;36195 -1;36264 -1;36316 -1;36406 -1;36444 -1;36505 -1;36577 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07804 B09216.0;20049 B09216.1;20299 B09216.2;20482 B09216.3;20707 B09216.4;23707 B09216.5;23855 B09216.6;23974 B09216.7;24035 B09216.8;29712 B09216.9;29834 B09216.10;30002 B09216.75;30104 B09216.12;33542 B09216.13;33698 B09216.14;34053 B09216.15;34235 B09216.16;29729 B09216.17;29842 B09216.18;30016 B09216.19;30113 B09216.20;33551 B09216.21;33707 B09216.22;34063 B09216.23;34245 B09216.24;36151 B09216.25;36195 B09216.26;36264 B09216.27;36316 B09216.28;36406 B09216.29;36444 B09216.30;36505 B09216.31;36577 B09216.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07801 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1041763) 33554432, degreeTerms% "07801 1;07803 -1;24760 -1;24991 -1;25366 -1;25494 -1;27794 -1;27983 -1;29219 -1;29519 -1;29712 -1;29834 -1;30002 -1;30104 -1;33542 -1;33698 -1;34053 -1;34235 -1;33086 -1;35069 -1;35269 -1;35371 -1;35769 -1;35804 -1;36015 -1;36067 -1;36151 -1;36195 -1;36264 -1;36316 -1;36406 -1;36444 -1;36505 -1;36577 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07803 B09216.0;24760 B09216.34;24991 B09216.35;25366 B09216.67;25494 B09216.37;27794 B09216.38;27983 B09216.39;29219 B09216.40;29519 B09216.41;29712 B09216.9;29834 B09216.10;30002 B09216.75;30104 B09216.12;33542 B09216.13;33698 B09216.14;34053 B09216.15;34235 B09216.16;33086 B09216.42;35069 B09216.43;35269 B09216.44;35371 B09216.45;35769 B09216.46;35804 B09216.47;36015 B09216.48;36067 B09216.49;36151 B09216.25;36195 B09216.26;36264 B09216.27;36316 B09216.28;36406 B09216.29;36444 B09216.30;36505 B09216.31;36577 B09216.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07801 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2810895) 67108864, degreeTerms% "07801 1;07802 -1;24783 -1;25006 -1;25387 -1;25509 -1;27802 -1;28001 -1;29237 -1;29537 -1;29729 -1;29842 -1;30016 -1;30113 -1;33551 -1;33707 -1;34063 -1;34245 -1;33086 -1;35069 -1;35269 -1;35371 -1;35769 -1;35804 -1;36015 -1;36067 -1;36151 -1;36195 -1;36264 -1;36316 -1;36406 -1;36444 -1;36505 -1;36577 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07802 B09216.0;24783 B09216.64;25006 B09216.72;25387 B09216.60;25509 B09216.55;27802 B09216.63;28001 B09216.56;29237 B09216.61;29537 B09216.57;29729 B09216.17;29842 B09216.18;30016 B09216.19;30113 B09216.20;33551 B09216.21;33707 B09216.22;34063 B09216.23;34245 B09216.24;33086 B09216.42;35069 B09216.43;35269 B09216.44;35371 B09216.45;35769 B09216.46;35804 B09216.47;36015 B09216.48;36067 B09216.49;36151 B09216.25;36195 B09216.26;36264 B09216.27;36316 B09216.28;36406 B09216.29;36444 B09216.30;36505 B09216.31;36577 B09216.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07808 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1273983) 33554432, degreeTerms% "07808 1;07814 -1;17184 -1;17583 -1;19964 -1;20579 -1;20300 -1;20708 -1;23856 -1;24036 -1;24993 -1;25496 -1;27984 -1;29520 -1;29836 -1;30105 -1;33699 -1;34236 -1;25005 -1;25508 -1;28000 -1;29536 -1;29841 -1;30112 -1;33706 -1;34244 -1;35070 -1;35372 -1;35805 -1;36068 -1;36196 -1;36317 -1;36445 -1;36578 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07814 B09216.0;17184 B09216.50;17583 B09216.51;19964 B09216.52;20579 B09216.53;20300 B09216.2;20708 B09216.4;23856 B09216.6;24036 B09216.8;24993 B09216.35;25496 B09216.37;27984 B09216.39;29520 B09216.41;29836 B09216.10;30105 B09216.12;33699 B09216.14;34236 B09216.16;25005 B09216.54;25508 B09216.55;28000 B09216.56;29536 B09216.57;29841 B09216.18;30112 B09216.20;33706 B09216.22;34244 B09216.24;35070 B09216.43;35372 B09216.45;35805 B09216.47;36068 B09216.49;36196 B09216.26;36317 B09216.28;36445 B09216.30;36578 B09216.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07808 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (414473) 16777216, degreeTerms% "07808 1;07813 -1;17334 -1;17583 -1;20431 -1;20579 -1;20483 -1;20708 -1;23975 -1;24036 -1;25377 -1;25496 -1;29220 -1;29520 -1;30011 -1;30105 -1;34054 -1;34236 -1;25369 -1;25508 -1;29236 -1;29536 -1;30004 -1;30112 -1;34062 -1;34244 -1;35270 -1;35372 -1;36016 -1;36068 -1;36265 -1;36317 -1;36506 -1;36578 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07813 B09216.0;17334 B09216.76;17583 B09216.51;20431 B09216.59;20579 B09216.53;20483 B09216.77;20708 B09216.4;23975 B09216.7;24036 B09216.8;25377 B09216.36;25496 B09216.37;29220 B09216.40;29520 B09216.41;30011 B09216.11;30105 B09216.12;34054 B09216.15;34236 B09216.16;25369 B09216.68;25508 B09216.55;29236 B09216.61;29536 B09216.57;30004 B09216.74;30112 B09216.20;34062 B09216.23;34244 B09216.24;35270 B09216.44;35372 B09216.45;36016 B09216.48;36068 B09216.49;36265 B09216.27;36317 B09216.28;36506 B09216.31;36578 B09216.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07808 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1244883) 33554432, degreeTerms% "07808 1;07812 -1;19012 -1;19964 -1;20431 -1;20579 -1;23708 -1;23856 -1;23975 -1;24036 -1;27795 -1;27984 -1;29220 -1;29520 -1;33543 -1;33699 -1;34054 -1;34236 -1;27801 -1;28000 -1;29236 -1;29536 -1;33550 -1;33706 -1;34062 -1;34244 -1;35770 -1;35805 -1;36016 -1;36068 -1;36407 -1;36445 -1;36506 -1;36578 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07812 B09216.0;19012 B09216.62;19964 B09216.52;20431 B09216.59;20579 B09216.53;23708 B09216.5;23856 B09216.6;23975 B09216.7;24036 B09216.8;27795 B09216.38;27984 B09216.39;29220 B09216.40;29520 B09216.41;33543 B09216.13;33699 B09216.14;34054 B09216.15;34236 B09216.16;27801 B09216.63;28000 B09216.56;29236 B09216.61;29536 B09216.57;33550 B09216.21;33706 B09216.22;34062 B09216.23;34244 B09216.24;35770 B09216.46;35805 B09216.47;36016 B09216.48;36068 B09216.49;36407 B09216.29;36445 B09216.30;36506 B09216.31;36578 B09216.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07808 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (415199) 67108864, degreeTerms% "07808 1;07811 -1;20050 -1;20300 -1;20483 -1;20708 -1;23708 -1;23856 -1;23975 -1;24036 -1;29714 -1;29836 -1;30011 -1;30105 -1;33543 -1;33699 -1;34054 -1;34236 -1;29727 -1;29841 -1;30004 -1;30112 -1;33550 -1;33706 -1;34062 -1;34244 -1;36152 -1;36196 -1;36265 -1;36317 -1;36407 -1;36445 -1;36506 -1;36578 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07811 B09216.0;20050 B09216.1;20300 B09216.2;20483 B09216.77;20708 B09216.4;23708 B09216.5;23856 B09216.6;23975 B09216.7;24036 B09216.8;29714 B09216.9;29836 B09216.10;30011 B09216.11;30105 B09216.12;33543 B09216.13;33699 B09216.14;34054 B09216.15;34236 B09216.16;29727 B09216.17;29841 B09216.18;30004 B09216.74;30112 B09216.20;33550 B09216.21;33706 B09216.22;34062 B09216.23;34244 B09216.24;36152 B09216.25;36196 B09216.26;36265 B09216.27;36317 B09216.28;36407 B09216.29;36445 B09216.30;36506 B09216.31;36578 B09216.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07808 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1738299) 67108864, degreeTerms% "07808 1;07810 -1;24762 -1;24993 -1;25377 -1;25496 -1;27795 -1;27984 -1;29220 -1;29520 -1;29714 -1;29836 -1;30011 -1;30105 -1;33543 -1;33699 -1;34054 -1;34236 -1;33089 -1;35070 -1;35270 -1;35372 -1;35770 -1;35805 -1;36016 -1;36068 -1;36152 -1;36196 -1;36265 -1;36317 -1;36407 -1;36445 -1;36506 -1;36578 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07810 B09216.0;24762 B09216.34;24993 B09216.35;25377 B09216.36;25496 B09216.37;27795 B09216.38;27984 B09216.39;29220 B09216.40;29520 B09216.41;29714 B09216.9;29836 B09216.10;30011 B09216.11;30105 B09216.12;33543 B09216.13;33699 B09216.14;34054 B09216.15;34236 B09216.16;33089 B09216.42;35070 B09216.43;35270 B09216.44;35372 B09216.45;35770 B09216.46;35805 B09216.47;36016 B09216.48;36068 B09216.49;36152 B09216.25;36196 B09216.26;36265 B09216.27;36317 B09216.28;36407 B09216.29;36445 B09216.30;36506 B09216.31;36578 B09216.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07808 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-372045) 16777216, degreeTerms% "07808 1;07809 -1;24781 -1;25005 -1;25369 -1;25508 -1;27801 -1;28000 -1;29236 -1;29536 -1;29727 -1;29841 -1;30004 -1;30112 -1;33550 -1;33706 -1;34062 -1;34244 -1;33089 -1;35070 -1;35270 -1;35372 -1;35770 -1;35805 -1;36016 -1;36068 -1;36152 -1;36196 -1;36265 -1;36317 -1;36407 -1;36445 -1;36506 -1;36578 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07809 B09216.0;24781 B09216.64;25005 B09216.54;25369 B09216.68;25508 B09216.55;27801 B09216.63;28000 B09216.56;29236 B09216.61;29536 B09216.57;29727 B09216.17;29841 B09216.18;30004 B09216.74;30112 B09216.20;33550 B09216.21;33706 B09216.22;34062 B09216.23;34244 B09216.24;33089 B09216.42;35070 B09216.43;35270 B09216.44;35372 B09216.45;35770 B09216.46;35805 B09216.47;36016 B09216.48;36068 B09216.49;36152 B09216.25;36196 B09216.26;36265 B09216.27;36317 B09216.28;36407 B09216.29;36445 B09216.30;36506 B09216.31;36578 B09216.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07815 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1003575) 67108864, degreeTerms% "07815 1;07821 -1;17185 -1;17584 -1;19962 -1;20581 -1;20301 -1;20709 -1;23857 -1;24038 -1;24995 -1;25497 -1;27982 -1;29522 -1;29838 -1;30108 -1;33703 -1;34240 -1;25007 -1;25510 -1;27999 -1;29539 -1;29844 -1;30116 -1;33711 -1;34249 -1;35073 -1;35375 -1;35806 -1;36069 -1;36197 -1;36318 -1;36446 -1;36579 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07821 B09216.0;17185 B09216.50;17584 B09216.51;19962 B09216.52;20581 B09216.53;20301 B09216.2;20709 B09216.4;23857 B09216.6;24038 B09216.8;24995 B09216.35;25497 B09216.37;27982 B09216.39;29522 B09216.41;29838 B09216.10;30108 B09216.12;33703 B09216.14;34240 B09216.16;25007 B09216.72;25510 B09216.55;27999 B09216.56;29539 B09216.57;29844 B09216.18;30116 B09216.20;33711 B09216.22;34249 B09216.24;35073 B09216.43;35375 B09216.45;35806 B09216.47;36069 B09216.49;36197 B09216.26;36318 B09216.28;36446 B09216.30;36579 B09216.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07815 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3066683) 33554432, degreeTerms% "07815 1;07820 -1;17350 -1;17584 -1;20433 -1;20581 -1;20497 -1;20709 -1;23977 -1;24038 -1;25378 -1;25497 -1;29222 -1;29522 -1;30014 -1;30108 -1;34058 -1;34240 -1;25388 -1;25510 -1;29239 -1;29539 -1;30019 -1;30116 -1;34067 -1;34249 -1;35273 -1;35375 -1;36017 -1;36069 -1;36266 -1;36318 -1;36507 -1;36579 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07820 B09216.0;17350 B09216.58;17584 B09216.51;20433 B09216.59;20581 B09216.53;20497 B09216.3;20709 B09216.4;23977 B09216.7;24038 B09216.8;25378 B09216.36;25497 B09216.37;29222 B09216.40;29522 B09216.41;30014 B09216.11;30108 B09216.12;34058 B09216.15;34240 B09216.16;25388 B09216.60;25510 B09216.55;29239 B09216.61;29539 B09216.57;30019 B09216.19;30116 B09216.20;34067 B09216.23;34249 B09216.24;35273 B09216.44;35375 B09216.45;36017 B09216.48;36069 B09216.49;36266 B09216.27;36318 B09216.28;36507 B09216.31;36579 B09216.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07815 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1485595) 33554432, degreeTerms% "07815 1;07819 -1;19001 -1;19962 -1;20433 -1;20581 -1;23709 -1;23857 -1;23977 -1;24038 -1;27793 -1;27982 -1;29222 -1;29522 -1;33547 -1;33703 -1;34058 -1;34240 -1;27800 -1;27999 -1;29239 -1;29539 -1;33555 -1;33711 -1;34067 -1;34249 -1;35763 -1;35806 -1;36017 -1;36069 -1;36408 -1;36446 -1;36507 -1;36579 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07819 B09216.0;19001 B09216.62;19962 B09216.52;20433 B09216.59;20581 B09216.53;23709 B09216.5;23857 B09216.6;23977 B09216.7;24038 B09216.8;27793 B09216.38;27982 B09216.39;29222 B09216.40;29522 B09216.41;33547 B09216.13;33703 B09216.14;34058 B09216.15;34240 B09216.16;27800 B09216.63;27999 B09216.56;29239 B09216.61;29539 B09216.57;33555 B09216.21;33711 B09216.22;34067 B09216.23;34249 B09216.24;35763 B09216.71;35806 B09216.47;36017 B09216.48;36069 B09216.49;36408 B09216.29;36446 B09216.30;36507 B09216.31;36579 B09216.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07815 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-5193209) 67108864, degreeTerms% "07815 1;07818 -1;20051 -1;20301 -1;20497 -1;20709 -1;23709 -1;23857 -1;23977 -1;24038 -1;29716 -1;29838 -1;30014 -1;30108 -1;33547 -1;33703 -1;34058 -1;34240 -1;29731 -1;29844 -1;30019 -1;30116 -1;33555 -1;33711 -1;34067 -1;34249 -1;36153 -1;36197 -1;36266 -1;36318 -1;36408 -1;36446 -1;36507 -1;36579 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07818 B09216.0;20051 B09216.1;20301 B09216.2;20497 B09216.3;20709 B09216.4;23709 B09216.5;23857 B09216.6;23977 B09216.7;24038 B09216.8;29716 B09216.9;29838 B09216.10;30014 B09216.11;30108 B09216.12;33547 B09216.13;33703 B09216.14;34058 B09216.15;34240 B09216.16;29731 B09216.17;29844 B09216.18;30019 B09216.19;30116 B09216.20;33555 B09216.21;33711 B09216.22;34067 B09216.23;34249 B09216.24;36153 B09216.25;36197 B09216.26;36266 B09216.27;36318 B09216.28;36408 B09216.29;36446 B09216.30;36507 B09216.31;36579 B09216.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07815 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1608175) 33554432, degreeTerms% "07815 1;07817 -1;24764 -1;24995 -1;25378 -1;25497 -1;27793 -1;27982 -1;29222 -1;29522 -1;29716 -1;29838 -1;30014 -1;30108 -1;33547 -1;33703 -1;34058 -1;34240 -1;33092 -1;35073 -1;35273 -1;35375 -1;35763 -1;35806 -1;36017 -1;36069 -1;36153 -1;36197 -1;36266 -1;36318 -1;36408 -1;36446 -1;36507 -1;36579 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07817 B09216.0;24764 B09216.34;24995 B09216.35;25378 B09216.36;25497 B09216.37;27793 B09216.38;27982 B09216.39;29222 B09216.40;29522 B09216.41;29716 B09216.9;29838 B09216.10;30014 B09216.11;30108 B09216.12;33547 B09216.13;33703 B09216.14;34058 B09216.15;34240 B09216.16;33092 B09216.42;35073 B09216.43;35273 B09216.44;35375 B09216.45;35763 B09216.71;35806 B09216.47;36017 B09216.48;36069 B09216.49;36153 B09216.25;36197 B09216.26;36266 B09216.27;36318 B09216.28;36408 B09216.29;36446 B09216.30;36507 B09216.31;36579 B09216.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07815 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1261725) 16777216, degreeTerms% "07815 1;07816 -1;24785 -1;25007 -1;25388 -1;25510 -1;27800 -1;27999 -1;29239 -1;29539 -1;29731 -1;29844 -1;30019 -1;30116 -1;33555 -1;33711 -1;34067 -1;34249 -1;33092 -1;35073 -1;35273 -1;35375 -1;35763 -1;35806 -1;36017 -1;36069 -1;36153 -1;36197 -1;36266 -1;36318 -1;36408 -1;36446 -1;36507 -1;36579 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07816 B09216.0;24785 B09216.64;25007 B09216.72;25388 B09216.60;25510 B09216.55;27800 B09216.63;27999 B09216.56;29239 B09216.61;29539 B09216.57;29731 B09216.17;29844 B09216.18;30019 B09216.19;30116 B09216.20;33555 B09216.21;33711 B09216.22;34067 B09216.23;34249 B09216.24;33092 B09216.42;35073 B09216.43;35273 B09216.44;35375 B09216.45;35763 B09216.71;35806 B09216.47;36017 B09216.48;36069 B09216.49;36153 B09216.25;36197 B09216.26;36266 B09216.27;36318 B09216.28;36408 B09216.29;36446 B09216.30;36507 B09216.31;36579 B09216.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨958, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07822 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-316365) 33554432, degreeTerms% "07822 1;07827 -1;17190 -1;17585 -1;19971 -1;20582 -1;20303 -1;20710 -1;23859 -1;24039 -1;25008 -2;25512 -2;28010 -2;29541 -2;29845 -2;30124 -2;33712 -2;34258 -2;35074 -1;35381 -1;35818 -1;36087 -1;36209 -1;36336 -1;36447 -1;36580 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07827 B09216.0;17190 B09216.50;17585 B09216.51;19971 B09216.52;20582 B09216.53;20303 B09216.2;20710 B09216.4;23859 B09216.6;24039 B09216.8;25008 B09216.78;25512 B09216.37;28010 B09216.39;29541 B09216.41;29845 B09216.79;30124 B09216.12;33712 B09216.14;34258 B09216.16;25008 B09216.72;25512 B09216.55;28010 B09216.56;29541 B09216.57;29845 B09216.73;30124 B09216.20;33712 B09216.22;34258 B09216.24;35074 B09216.43;35381 B09216.45;35818 B09216.47;36087 B09216.49;36209 B09216.26;36336 B09216.28;36447 B09216.30;36580 B09216.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09264
end
