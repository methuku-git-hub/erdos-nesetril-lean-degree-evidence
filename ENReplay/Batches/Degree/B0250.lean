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
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows15936
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P025
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P049
public import ENReplay.Keys.P052
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P070
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P075

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows16000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13755 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-162913) 8388608, degreeTerms% "13755 1;13761 -1;23038 -1;24003 -1;29297 -1;34002 -1;29523 -1;34139 -1;36064 -1;40142 -1;31478 -1;34163 -1;39063 -1;40167 -1;39537 -1;40670 -1;44428 -1;44662 -1;38571 -1;44957 -1;41619 -1;45387 -1;41689 -1;45505 -1;42987 -1;46288 -1;45297 -1;45530 -1;46229 -1;46318 -1;46419 -1;46593 -1;46750 -1;46845 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13761 B15936.0;23038 B15936.58;24003 B15936.59;29297 B15936.2;34002 B15936.4;29523 B15936.35;34139 B15936.37;36064 B15936.6;40142 B15936.8;31478 B15936.76;34163 B15936.61;39063 B15936.10;40167 B15936.12;39537 B15936.39;40670 B15936.41;44428 B15936.14;44662 B15936.16;38571 B15936.51;44957 B15936.53;41619 B15936.18;45387 B15936.20;41689 B15936.43;45505 B15936.45;42987 B15936.22;46288 B15936.24;45297 B15936.77;45530 B15936.57;46229 B15936.26;46318 B15936.28;46419 B15936.80;46593 B15936.81;46750 B15936.30;46845 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13755 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-552059) 67108864, degreeTerms% "13755 1;13760 -1;23063 -1;24003 -1;29329 -1;34002 -1;31511 -1;34139 -1;39098 -1;40142 -1;29542 -1;34163 -1;36073 -1;40167 -1;39573 -1;40670 -1;44450 -1;44662 -1;38598 -1;44957 -1;41605 -1;45387 -1;45332 -1;45505 -1;46223 -1;46288 -1;41693 -1;45530 -1;42994 -1;46318 -1;46433 -1;46593 -1;46767 -1;46845 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13760 B15936.0;23063 B15936.66;24003 B15936.59;29329 B15936.3;34002 B15936.4;31511 B15936.36;34139 B15936.37;39098 B15936.7;40142 B15936.8;29542 B15936.68;34163 B15936.61;36073 B15936.11;40167 B15936.12;39573 B15936.40;40670 B15936.41;44450 B15936.15;44662 B15936.16;38598 B15936.52;44957 B15936.53;41605 B15936.19;45387 B15936.20;45332 B15936.44;45505 B15936.45;46223 B15936.82;46288 B15936.24;41693 B15936.56;45530 B15936.57;42994 B15936.27;46318 B15936.28;46433 B15936.69;46593 B15936.81;46767 B15936.31;46845 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13755 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-714055) 67108864, degreeTerms% "13755 1;13759 -1;25937 -1;29297 -1;29329 -1;34002 -1;33267 -1;36064 -1;39098 -1;40142 -1;33232 -1;39063 -1;36073 -1;40167 -1;44203 -1;44428 -1;44450 -1;44662 -1;37414 -1;41619 -1;41605 -1;45387 -1;42184 -1;42987 -1;46223 -1;46288 -1;42137 -1;46229 -1;42994 -1;46318 -1;46649 -1;46750 -1;46767 -1;46845 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13759 B15936.0;25937 B15936.87;29297 B15936.2;29329 B15936.3;34002 B15936.4;33267 B15936.5;36064 B15936.6;39098 B15936.7;40142 B15936.8;33232 B15936.9;39063 B15936.10;36073 B15936.11;40167 B15936.12;44203 B15936.13;44428 B15936.14;44450 B15936.15;44662 B15936.16;37414 B15936.84;41619 B15936.18;41605 B15936.19;45387 B15936.20;42184 B15936.21;42987 B15936.22;46223 B15936.82;46288 B15936.24;42137 B15936.25;46229 B15936.26;42994 B15936.27;46318 B15936.28;46649 B15936.29;46750 B15936.30;46767 B15936.31;46845 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13755 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-147931) 8388608, degreeTerms% "13755 1;13758 -1;26894 -1;29523 -1;31511 -1;34139 -1;33267 -1;36064 -1;39098 -1;40142 -1;38730 -1;39537 -1;39573 -1;40670 -1;44203 -1;44428 -1;44450 -1;44662 -1;39510 -1;41689 -1;45332 -1;45505 -1;42184 -1;42987 -1;46223 -1;46288 -1;46373 -1;46419 -1;46433 -1;46593 -1;46649 -1;46750 -1;46767 -1;46845 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13758 B15936.0;26894 B15936.34;29523 B15936.35;31511 B15936.36;34139 B15936.37;33267 B15936.5;36064 B15936.6;39098 B15936.7;40142 B15936.8;38730 B15936.85;39537 B15936.39;39573 B15936.40;40670 B15936.41;44203 B15936.13;44428 B15936.14;44450 B15936.15;44662 B15936.16;39510 B15936.42;41689 B15936.43;45332 B15936.44;45505 B15936.45;42184 B15936.21;42987 B15936.22;46223 B15936.82;46288 B15936.24;46373 B15936.86;46419 B15936.80;46433 B15936.69;46593 B15936.81;46649 B15936.29;46750 B15936.30;46767 B15936.31;46845 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13755 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-558073) 67108864, degreeTerms% "13755 1;13757 -1;26840 -1;31478 -1;29542 -1;34163 -1;33232 -1;39063 -1;36073 -1;40167 -1;38730 -1;39537 -1;39573 -1;40670 -1;44203 -1;44428 -1;44450 -1;44662 -1;39437 -1;45297 -1;41693 -1;45530 -1;42137 -1;46229 -1;42994 -1;46318 -1;46373 -1;46419 -1;46433 -1;46593 -1;46649 -1;46750 -1;46767 -1;46845 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13757 B15936.0;26840 B15936.72;31478 B15936.76;29542 B15936.68;34163 B15936.61;33232 B15936.9;39063 B15936.10;36073 B15936.11;40167 B15936.12;38730 B15936.85;39537 B15936.39;39573 B15936.40;40670 B15936.41;44203 B15936.13;44428 B15936.14;44450 B15936.15;44662 B15936.16;39437 B15936.54;45297 B15936.77;41693 B15936.56;45530 B15936.57;42137 B15936.25;46229 B15936.26;42994 B15936.27;46318 B15936.28;46373 B15936.86;46419 B15936.80;46433 B15936.69;46593 B15936.81;46649 B15936.29;46750 B15936.30;46767 B15936.31;46845 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13755 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-747979) 67108864, degreeTerms% "13755 1;13756 -1;36808 -1;38571 -1;38598 -1;44957 -1;37414 -1;41619 -1;41605 -1;45387 -1;39510 -1;41689 -1;45332 -1;45505 -1;42184 -1;42987 -1;46223 -1;46288 -1;39437 -1;45297 -1;41693 -1;45530 -1;42137 -1;46229 -1;42994 -1;46318 -1;46373 -1;46419 -1;46433 -1;46593 -1;46649 -1;46750 -1;46767 -1;46845 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13756 B15936.0;36808 B15936.75;38571 B15936.51;38598 B15936.52;44957 B15936.53;37414 B15936.84;41619 B15936.18;41605 B15936.19;45387 B15936.20;39510 B15936.42;41689 B15936.43;45332 B15936.44;45505 B15936.45;42184 B15936.21;42987 B15936.22;46223 B15936.82;46288 B15936.24;39437 B15936.54;45297 B15936.77;41693 B15936.56;45530 B15936.57;42137 B15936.25;46229 B15936.26;42994 B15936.27;46318 B15936.28;46373 B15936.86;46419 B15936.80;46433 B15936.69;46593 B15936.81;46649 B15936.29;46750 B15936.30;46767 B15936.31;46845 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13762 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1013343) 67108864, degreeTerms% "13762 1;13768 -1;23039 -1;24004 -1;29301 -1;34004 -1;29519 -1;34137 -1;36067 -1;40144 -1;31479 -1;34164 -1;39066 -1;40171 -1;39534 -1;40668 -1;44430 -1;44663 -1;38573 -1;44958 -1;41628 -1;45388 -1;41687 -1;45504 -1;42989 -1;46289 -1;45311 -1;45531 -1;46246 -1;46320 -1;46417 -1;46591 -1;46751 -1;46846 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13768 B15936.0;23039 B15936.58;24004 B15936.59;29301 B15936.2;34004 B15936.4;29519 B15936.35;34137 B15936.37;36067 B15936.6;40144 B15936.8;31479 B15936.76;34164 B15936.61;39066 B15936.10;40171 B15936.12;39534 B15936.39;40668 B15936.41;44430 B15936.14;44663 B15936.16;38573 B15936.51;44958 B15936.53;41628 B15936.63;45388 B15936.20;41687 B15936.43;45504 B15936.45;42989 B15936.22;46289 B15936.24;45311 B15936.77;45531 B15936.57;46246 B15936.64;46320 B15936.28;46417 B15936.80;46591 B15936.81;46751 B15936.30;46846 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13762 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-200489) 33554432, degreeTerms% "13762 1;13767 -1;23065 -1;24004 -1;29343 -1;34004 -1;31509 -1;34137 -1;39100 -1;40144 -1;29543 -1;34164 -1;36088 -1;40171 -1;39572 -1;40668 -1;44452 -1;44663 -1;38608 -1;44958 -1;41632 -1;45388 -1;45330 -1;45504 -1;46224 -1;46289 -1;41702 -1;45531 -1;43011 -1;46320 -1;46432 -1;46591 -1;46769 -1;46846 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13767 B15936.0;23065 B15936.66;24004 B15936.59;29343 B15936.3;34004 B15936.4;31509 B15936.36;34137 B15936.37;39100 B15936.7;40144 B15936.8;29543 B15936.68;34164 B15936.61;36088 B15936.11;40171 B15936.12;39572 B15936.40;40668 B15936.41;44452 B15936.15;44663 B15936.16;38608 B15936.52;44958 B15936.53;41632 B15936.74;45388 B15936.20;45330 B15936.44;45504 B15936.45;46224 B15936.82;46289 B15936.24;41702 B15936.56;45531 B15936.57;43011 B15936.27;46320 B15936.28;46432 B15936.69;46591 B15936.81;46769 B15936.31;46846 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13762 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-514847) 67108864, degreeTerms% "13762 1;13766 -1;25953 -1;29301 -1;29343 -1;34004 -1;33288 -1;36067 -1;39100 -1;40144 -1;33278 -1;39066 -1;36088 -1;40171 -1;44205 -1;44430 -1;44452 -1;44663 -1;37438 -1;41628 -1;41632 -1;45388 -1;42205 -1;42989 -1;46224 -1;46289 -1;42189 -1;46246 -1;43011 -1;46320 -1;46650 -1;46751 -1;46769 -1;46846 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13766 B15936.0;25953 B15936.1;29301 B15936.2;29343 B15936.3;34004 B15936.4;33288 B15936.5;36067 B15936.6;39100 B15936.7;40144 B15936.8;33278 B15936.9;39066 B15936.10;36088 B15936.11;40171 B15936.12;44205 B15936.13;44430 B15936.14;44452 B15936.15;44663 B15936.16;37438 B15936.17;41628 B15936.63;41632 B15936.74;45388 B15936.20;42205 B15936.21;42989 B15936.22;46224 B15936.82;46289 B15936.24;42189 B15936.25;46246 B15936.64;43011 B15936.27;46320 B15936.28;46650 B15936.29;46751 B15936.30;46769 B15936.31;46846 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13762 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-462609) 16777216, degreeTerms% "13762 1;13765 -1;26864 -1;29519 -1;31509 -1;34137 -1;33288 -1;36067 -1;39100 -1;40144 -1;38723 -1;39534 -1;39572 -1;40668 -1;44205 -1;44430 -1;44452 -1;44663 -1;39466 -1;41687 -1;45330 -1;45504 -1;42205 -1;42989 -1;46224 -1;46289 -1;46365 -1;46417 -1;46432 -1;46591 -1;46650 -1;46751 -1;46769 -1;46846 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13765 B15936.0;26864 B15936.34;29519 B15936.35;31509 B15936.36;34137 B15936.37;33288 B15936.5;36067 B15936.6;39100 B15936.7;40144 B15936.8;38723 B15936.85;39534 B15936.39;39572 B15936.40;40668 B15936.41;44205 B15936.13;44430 B15936.14;44452 B15936.15;44663 B15936.16;39466 B15936.42;41687 B15936.43;45330 B15936.44;45504 B15936.45;42205 B15936.21;42989 B15936.22;46224 B15936.82;46289 B15936.24;46365 B15936.86;46417 B15936.80;46432 B15936.69;46591 B15936.81;46650 B15936.29;46751 B15936.30;46769 B15936.31;46846 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13762 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-253451) 33554432, degreeTerms% "13762 1;13764 -1;26841 -1;31479 -1;29543 -1;34164 -1;33278 -1;39066 -1;36088 -1;40171 -1;38723 -1;39534 -1;39572 -1;40668 -1;44205 -1;44430 -1;44452 -1;44663 -1;39449 -1;45311 -1;41702 -1;45531 -1;42189 -1;46246 -1;43011 -1;46320 -1;46365 -1;46417 -1;46432 -1;46591 -1;46650 -1;46751 -1;46769 -1;46846 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13764 B15936.0;26841 B15936.72;31479 B15936.76;29543 B15936.68;34164 B15936.61;33278 B15936.9;39066 B15936.10;36088 B15936.11;40171 B15936.12;38723 B15936.85;39534 B15936.39;39572 B15936.40;40668 B15936.41;44205 B15936.13;44430 B15936.14;44452 B15936.15;44663 B15936.16;39449 B15936.54;45311 B15936.77;41702 B15936.56;45531 B15936.57;42189 B15936.25;46246 B15936.64;43011 B15936.27;46320 B15936.28;46365 B15936.86;46417 B15936.80;46432 B15936.69;46591 B15936.81;46650 B15936.29;46751 B15936.30;46769 B15936.31;46846 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13762 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-29617) 1048576, degreeTerms% "13762 1;13763 -1;36815 -1;38573 -1;38608 -1;44958 -1;37438 -1;41628 -1;41632 -1;45388 -1;39466 -1;41687 -1;45330 -1;45504 -1;42205 -1;42989 -1;46224 -1;46289 -1;39449 -1;45311 -1;41702 -1;45531 -1;42189 -1;46246 -1;43011 -1;46320 -1;46365 -1;46417 -1;46432 -1;46591 -1;46650 -1;46751 -1;46769 -1;46846 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13763 B15936.0;36815 B15936.50;38573 B15936.51;38608 B15936.52;44958 B15936.53;37438 B15936.17;41628 B15936.63;41632 B15936.74;45388 B15936.20;39466 B15936.42;41687 B15936.43;45330 B15936.44;45504 B15936.45;42205 B15936.21;42989 B15936.22;46224 B15936.82;46289 B15936.24;39449 B15936.54;45311 B15936.77;41702 B15936.56;45531 B15936.57;42189 B15936.25;46246 B15936.64;43011 B15936.27;46320 B15936.28;46365 B15936.86;46417 B15936.80;46432 B15936.69;46591 B15936.81;46650 B15936.29;46751 B15936.30;46769 B15936.31;46846 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13769 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1254465) 67108864, degreeTerms% "13769 1;13775 -1;23040 -1;24005 -1;29302 -1;34013 -1;29524 -1;34150 -1;36052 -1;40145 -1;31491 -1;34180 -1;39078 -1;40179 -1;39560 -1;40682 -1;44433 -1;44664 -1;38532 -1;44933 -1;41595 -1;45389 -1;41650 -1;45506 -1;42963 -1;46290 -1;45343 -1;45540 -1;46247 -1;46321 -1;46420 -1;46594 -1;46752 -1;46847 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13775 B15936.0;23040 B15936.58;24005 B15936.59;29302 B15936.2;34013 B15936.4;29524 B15936.35;34150 B15936.37;36052 B15936.6;40145 B15936.8;31491 B15936.76;34180 B15936.61;39078 B15936.10;40179 B15936.12;39560 B15936.39;40682 B15936.41;44433 B15936.14;44664 B15936.16;38532 B15936.51;44933 B15936.53;41595 B15936.63;45389 B15936.20;41650 B15936.43;45506 B15936.45;42963 B15936.22;46290 B15936.24;45343 B15936.77;45540 B15936.57;46247 B15936.64;46321 B15936.28;46420 B15936.80;46594 B15936.81;46752 B15936.30;46847 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13769 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-199029) 16777216, degreeTerms% "13769 1;13774 -1;23066 -1;24005 -1;29344 -1;34013 -1;31512 -1;34150 -1;39102 -1;40145 -1;29566 -1;34180 -1;36093 -1;40179 -1;39584 -1;40682 -1;44454 -1;44664 -1;38582 -1;44933 -1;41631 -1;45389 -1;45320 -1;45506 -1;46213 -1;46290 -1;41725 -1;45540 -1;43016 -1;46321 -1;46442 -1;46594 -1;46770 -1;46847 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13774 B15936.0;23066 B15936.66;24005 B15936.59;29344 B15936.3;34013 B15936.4;31512 B15936.36;34150 B15936.37;39102 B15936.7;40145 B15936.8;29566 B15936.68;34180 B15936.61;36093 B15936.11;40179 B15936.12;39584 B15936.40;40682 B15936.41;44454 B15936.15;44664 B15936.16;38582 B15936.52;44933 B15936.53;41631 B15936.19;45389 B15936.20;45320 B15936.44;45506 B15936.45;46213 B15936.23;46290 B15936.24;41725 B15936.56;45540 B15936.57;43016 B15936.27;46321 B15936.28;46442 B15936.69;46594 B15936.81;46770 B15936.31;46847 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13769 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-636865) 33554432, degreeTerms% "13769 1;13773 -1;25954 -1;29302 -1;29344 -1;34013 -1;33299 -1;36052 -1;39102 -1;40145 -1;33304 -1;39078 -1;36093 -1;40179 -1;44208 -1;44433 -1;44454 -1;44664 -1;37422 -1;41595 -1;41631 -1;45389 -1;42208 -1;42963 -1;46213 -1;46290 -1;42220 -1;46247 -1;43016 -1;46321 -1;46651 -1;46752 -1;46770 -1;46847 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13773 B15936.0;25954 B15936.1;29302 B15936.2;29344 B15936.3;34013 B15936.4;33299 B15936.5;36052 B15936.6;39102 B15936.7;40145 B15936.8;33304 B15936.9;39078 B15936.10;36093 B15936.11;40179 B15936.12;44208 B15936.13;44433 B15936.14;44454 B15936.15;44664 B15936.16;37422 B15936.17;41595 B15936.63;41631 B15936.19;45389 B15936.20;42208 B15936.21;42963 B15936.22;46213 B15936.23;46290 B15936.24;42220 B15936.25;46247 B15936.64;43016 B15936.27;46321 B15936.28;46651 B15936.29;46752 B15936.30;46770 B15936.31;46847 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13769 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2058761) 67108864, degreeTerms% "13769 1;13772 -1;26895 -1;29524 -1;31512 -1;34150 -1;33299 -1;36052 -1;39102 -1;40145 -1;38743 -1;39560 -1;39584 -1;40682 -1;44208 -1;44433 -1;44454 -1;44664 -1;39478 -1;41650 -1;45320 -1;45506 -1;42208 -1;42963 -1;46213 -1;46290 -1;46388 -1;46420 -1;46442 -1;46594 -1;46651 -1;46752 -1;46770 -1;46847 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13772 B15936.0;26895 B15936.34;29524 B15936.35;31512 B15936.36;34150 B15936.37;33299 B15936.5;36052 B15936.6;39102 B15936.7;40145 B15936.8;38743 B15936.38;39560 B15936.39;39584 B15936.40;40682 B15936.41;44208 B15936.13;44433 B15936.14;44454 B15936.15;44664 B15936.16;39478 B15936.42;41650 B15936.43;45320 B15936.44;45506 B15936.45;42208 B15936.21;42963 B15936.22;46213 B15936.23;46290 B15936.24;46388 B15936.46;46420 B15936.80;46442 B15936.69;46594 B15936.81;46651 B15936.29;46752 B15936.30;46770 B15936.31;46847 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16016

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13769 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-179275) 8388608, degreeTerms% "13769 1;13771 -1;26902 -1;31491 -1;29566 -1;34180 -1;33304 -1;39078 -1;36093 -1;40179 -1;38743 -1;39560 -1;39584 -1;40682 -1;44208 -1;44433 -1;44454 -1;44664 -1;39486 -1;45343 -1;41725 -1;45540 -1;42220 -1;46247 -1;43016 -1;46321 -1;46388 -1;46420 -1;46442 -1;46594 -1;46651 -1;46752 -1;46770 -1;46847 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13771 B15936.0;26902 B15936.72;31491 B15936.76;29566 B15936.68;34180 B15936.61;33304 B15936.9;39078 B15936.10;36093 B15936.11;40179 B15936.12;38743 B15936.38;39560 B15936.39;39584 B15936.40;40682 B15936.41;44208 B15936.13;44433 B15936.14;44454 B15936.15;44664 B15936.16;39486 B15936.54;45343 B15936.77;41725 B15936.56;45540 B15936.57;42220 B15936.25;46247 B15936.64;43016 B15936.27;46321 B15936.28;46388 B15936.46;46420 B15936.80;46442 B15936.69;46594 B15936.81;46651 B15936.29;46752 B15936.30;46770 B15936.31;46847 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13769 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1942049) 67108864, degreeTerms% "13769 1;13770 -1;36779 -1;38532 -1;38582 -1;44933 -1;37422 -1;41595 -1;41631 -1;45389 -1;39478 -1;41650 -1;45320 -1;45506 -1;42208 -1;42963 -1;46213 -1;46290 -1;39486 -1;45343 -1;41725 -1;45540 -1;42220 -1;46247 -1;43016 -1;46321 -1;46388 -1;46420 -1;46442 -1;46594 -1;46651 -1;46752 -1;46770 -1;46847 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13770 B15936.0;36779 B15936.50;38532 B15936.51;38582 B15936.52;44933 B15936.53;37422 B15936.17;41595 B15936.63;41631 B15936.19;45389 B15936.20;39478 B15936.42;41650 B15936.43;45320 B15936.44;45506 B15936.45;42208 B15936.21;42963 B15936.22;46213 B15936.23;46290 B15936.24;39486 B15936.54;45343 B15936.77;41725 B15936.56;45540 B15936.57;42220 B15936.25;46247 B15936.64;43016 B15936.27;46321 B15936.28;46388 B15936.46;46420 B15936.80;46442 B15936.69;46594 B15936.81;46651 B15936.29;46752 B15936.30;46770 B15936.31;46847 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13776 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-465819) 33554432, degreeTerms% "13776 1;13780 -1;23044 -1;24007 -1;29309 -1;34014 -1;29531 -1;34154 -2;36059 -1;40149 -2;31498 -1;39081 -1;39563 -1;40683 -1;44436 -1;44665 -1;38537 -1;44937 -1;41605 -1;45390 -1;41660 -1;45510 -2;42971 -1;46294 -2;45327 -1;46223 -1;46423 -1;46595 -1;46755 -1;46848 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13780 B15936.33;23044 B15936.58;24007 B15936.59;29309 B15936.2;34014 B15936.4;29531 B15936.35;34154 B15936.37;36059 B15936.6;40149 B15936.8;31498 B15936.76;34154 B15936.61;39081 B15936.10;40149 B15936.12;39563 B15936.39;40683 B15936.41;44436 B15936.14;44665 B15936.16;38537 B15936.51;44937 B15936.53;41605 B15936.63;45390 B15936.20;41660 B15936.43;45510 B15936.45;42971 B15936.22;46294 B15936.24;45327 B15936.55;45510 B15936.57;46223 B15936.26;46294 B15936.28;46423 B15936.80;46595 B15936.81;46755 B15936.30;46848 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13776 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-465819) 33554432, degreeTerms% "13776 1;13780 -1;23044 -1;24007 -1;29309 -1;34014 -1;31498 -1;34154 -2;39081 -1;40149 -2;29531 -1;36059 -1;39563 -1;40683 -1;44436 -1;44665 -1;38537 -1;44937 -1;41605 -1;45390 -1;45327 -1;45510 -2;46223 -1;46294 -2;41660 -1;42971 -1;46423 -1;46595 -1;46755 -1;46848 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13780 B15936.33;23044 B15936.58;24007 B15936.59;29309 B15936.2;34014 B15936.4;29531 B15936.35;34154 B15936.37;36059 B15936.6;40149 B15936.8;31498 B15936.76;34154 B15936.61;39081 B15936.10;40149 B15936.12;39563 B15936.39;40683 B15936.41;44436 B15936.14;44665 B15936.16;38537 B15936.51;44937 B15936.53;41605 B15936.63;45390 B15936.20;41660 B15936.43;45510 B15936.45;42971 B15936.22;46294 B15936.24;45327 B15936.55;45510 B15936.57;46223 B15936.26;46294 B15936.28;46423 B15936.80;46595 B15936.81;46755 B15936.30;46848 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13776 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-527267) 33554432, degreeTerms% "13776 1;13779 -1;25955 -1;29309 -2;34014 -1;33301 -2;36059 -2;39081 -2;40149 -2;44209 -1;44436 -2;44665 -1;37423 -1;41605 -2;45390 -1;42211 -2;42971 -2;46223 -2;46294 -2;46652 -1;46755 -2;46848 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13779 B15936.0;25955 B15936.1;29309 B15936.2;29309 B15936.3;34014 B15936.4;33301 B15936.5;36059 B15936.6;39081 B15936.7;40149 B15936.8;33301 B15936.9;39081 B15936.10;36059 B15936.11;40149 B15936.12;44209 B15936.13;44436 B15936.14;44436 B15936.15;44665 B15936.16;37423 B15936.17;41605 B15936.63;41605 B15936.74;45390 B15936.20;42211 B15936.21;42971 B15936.22;46223 B15936.23;46294 B15936.24;42211 B15936.25;46223 B15936.26;42971 B15936.27;46294 B15936.28;46652 B15936.29;46755 B15936.30;46755 B15936.31;46848 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13776 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-134039) 16777216, degreeTerms% "13776 1;13778 -1;26897 -1;29531 -1;31498 -1;34154 -1;33301 -1;36059 -1;39081 -1;40149 -1;38744 -1;39563 -2;40683 -1;44209 -1;44436 -2;44665 -1;39479 -1;41660 -1;45327 -1;45510 -1;42211 -1;42971 -1;46223 -1;46294 -1;46389 -1;46423 -2;46595 -1;46652 -1;46755 -2;46848 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13778 B15936.33;26897 B15936.34;29531 B15936.35;31498 B15936.67;34154 B15936.37;33301 B15936.5;36059 B15936.6;39081 B15936.7;40149 B15936.8;38744 B15936.38;39563 B15936.39;39563 B15936.40;40683 B15936.41;44209 B15936.13;44436 B15936.14;44436 B15936.15;44665 B15936.16;39479 B15936.42;41660 B15936.43;45327 B15936.44;45510 B15936.45;42211 B15936.21;42971 B15936.22;46223 B15936.23;46294 B15936.24;46389 B15936.46;46423 B15936.80;46423 B15936.69;46595 B15936.81;46652 B15936.29;46755 B15936.30;46755 B15936.31;46848 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13776 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-134039) 16777216, degreeTerms% "13776 1;13778 -1;26897 -1;31498 -1;29531 -1;34154 -1;33301 -1;39081 -1;36059 -1;40149 -1;38744 -1;39563 -2;40683 -1;44209 -1;44436 -2;44665 -1;39479 -1;45327 -1;41660 -1;45510 -1;42211 -1;46223 -1;42971 -1;46294 -1;46389 -1;46423 -2;46595 -1;46652 -1;46755 -2;46848 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13778 B15936.33;26897 B15936.34;29531 B15936.35;31498 B15936.67;34154 B15936.37;33301 B15936.5;36059 B15936.6;39081 B15936.7;40149 B15936.8;38744 B15936.38;39563 B15936.39;39563 B15936.40;40683 B15936.41;44209 B15936.13;44436 B15936.14;44436 B15936.15;44665 B15936.16;39479 B15936.42;41660 B15936.43;45327 B15936.44;45510 B15936.45;42211 B15936.21;42971 B15936.22;46223 B15936.23;46294 B15936.24;46389 B15936.46;46423 B15936.80;46423 B15936.69;46595 B15936.81;46652 B15936.29;46755 B15936.30;46755 B15936.31;46848 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13776 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-750719) 33554432, degreeTerms% "13776 1;13777 -1;36780 -1;38537 -2;44937 -1;37423 -1;41605 -2;45390 -1;39479 -2;41660 -2;45327 -2;45510 -2;42211 -2;42971 -2;46223 -2;46294 -2;46389 -1;46423 -2;46595 -1;46652 -1;46755 -2;46848 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13777 B15936.0;36780 B15936.50;38537 B15936.51;38537 B15936.52;44937 B15936.53;37423 B15936.17;41605 B15936.63;41605 B15936.74;45390 B15936.20;39479 B15936.42;41660 B15936.43;45327 B15936.44;45510 B15936.45;42211 B15936.21;42971 B15936.22;46223 B15936.23;46294 B15936.24;39479 B15936.54;45327 B15936.55;41660 B15936.56;45510 B15936.57;42211 B15936.25;46223 B15936.26;42971 B15936.27;46294 B15936.28;46389 B15936.46;46423 B15936.80;46423 B15936.69;46595 B15936.81;46652 B15936.29;46755 B15936.30;46755 B15936.31;46848 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13781 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-785853) 67108864, degreeTerms% "13781 1;13787 -1;23045 -1;24009 -1;29305 -1;34015 -1;29527 -1;34155 -1;36054 -1;40150 -1;31499 -1;34184 -1;39083 -1;40182 -1;39565 -1;40685 -1;44437 -1;44667 -1;38539 -1;44942 -1;41599 -1;45393 -1;41654 -1;45513 -1;42966 -1;46295 -1;45341 -1;45545 -1;46250 -1;46324 -1;46424 -1;46596 -1;46756 -1;46849 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13787 B15936.0;23045 B15936.58;24009 B15936.59;29305 B15936.2;34015 B15936.4;29527 B15936.35;34155 B15936.37;36054 B15936.6;40150 B15936.8;31499 B15936.76;34184 B15936.61;39083 B15936.10;40182 B15936.12;39565 B15936.39;40685 B15936.41;44437 B15936.14;44667 B15936.16;38539 B15936.51;44942 B15936.53;41599 B15936.63;45393 B15936.20;41654 B15936.43;45513 B15936.45;42966 B15936.22;46295 B15936.24;45341 B15936.77;45545 B15936.57;46250 B15936.64;46324 B15936.28;46424 B15936.47;46596 B15936.49;46756 B15936.30;46849 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13781 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1334225) 67108864, degreeTerms% "13781 1;13786 -1;23068 -1;24009 -1;29335 -1;34015 -1;31505 -1;34155 -1;39103 -1;40150 -1;29567 -1;34184 -1;36086 -1;40182 -1;39588 -1;40685 -1;44456 -1;44667 -1;38586 -1;44942 -1;41621 -1;45393 -1;45302 -1;45513 -1;46215 -1;46295 -1;41723 -1;45545 -1;43008 -1;46324 -1;46446 -1;46596 -1;46772 -1;46849 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13786 B15936.0;23068 B15936.66;24009 B15936.59;29335 B15936.3;34015 B15936.4;31505 B15936.67;34155 B15936.37;39103 B15936.7;40150 B15936.8;29567 B15936.68;34184 B15936.61;36086 B15936.11;40182 B15936.12;39588 B15936.40;40685 B15936.41;44456 B15936.15;44667 B15936.16;38586 B15936.52;44942 B15936.53;41621 B15936.19;45393 B15936.20;45302 B15936.83;45513 B15936.45;46215 B15936.23;46295 B15936.24;41723 B15936.56;45545 B15936.57;43008 B15936.27;46324 B15936.28;46446 B15936.69;46596 B15936.49;46772 B15936.31;46849 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13781 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-530367) 67108864, degreeTerms% "13781 1;13785 -1;25936 -1;29305 -1;29335 -1;34015 -1;33236 -1;36054 -1;39103 -1;40150 -1;33268 -1;39083 -1;36086 -1;40182 -1;44210 -1;44437 -1;44456 -1;44667 -1;37409 -1;41599 -1;41621 -1;45393 -1;42140 -1;42966 -1;46215 -1;46295 -1;42185 -1;46250 -1;43008 -1;46324 -1;46653 -1;46756 -1;46772 -1;46849 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13785 B15936.0;25936 B15936.1;29305 B15936.2;29335 B15936.3;34015 B15936.4;33236 B15936.5;36054 B15936.6;39103 B15936.7;40150 B15936.8;33268 B15936.9;39083 B15936.10;36086 B15936.11;40182 B15936.12;44210 B15936.13;44437 B15936.14;44456 B15936.15;44667 B15936.16;37409 B15936.17;41599 B15936.63;41621 B15936.19;45393 B15936.20;42140 B15936.21;42966 B15936.22;46215 B15936.23;46295 B15936.24;42185 B15936.25;46250 B15936.64;43008 B15936.27;46324 B15936.28;46653 B15936.29;46756 B15936.30;46772 B15936.31;46849 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13781 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-488273) 33554432, degreeTerms% "13781 1;13784 -1;26856 -1;29527 -1;31505 -1;34155 -1;33236 -1;36054 -1;39103 -1;40150 -1;38740 -1;39565 -1;39588 -1;40685 -1;44210 -1;44437 -1;44456 -1;44667 -1;39440 -1;41654 -1;45302 -1;45513 -1;42140 -1;42966 -1;46215 -1;46295 -1;46383 -1;46424 -1;46446 -1;46596 -1;46653 -1;46756 -1;46772 -1;46849 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13784 B15936.0;26856 B15936.34;29527 B15936.35;31505 B15936.67;34155 B15936.37;33236 B15936.5;36054 B15936.6;39103 B15936.7;40150 B15936.8;38740 B15936.78;39565 B15936.39;39588 B15936.40;40685 B15936.41;44210 B15936.13;44437 B15936.14;44456 B15936.15;44667 B15936.16;39440 B15936.42;41654 B15936.43;45302 B15936.83;45513 B15936.45;42140 B15936.21;42966 B15936.22;46215 B15936.23;46295 B15936.24;46383 B15936.79;46424 B15936.47;46446 B15936.69;46596 B15936.49;46653 B15936.29;46756 B15936.30;46772 B15936.31;46849 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13781 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1077071) 67108864, degreeTerms% "13781 1;13783 -1;26903 -1;31499 -1;29567 -1;34184 -1;33268 -1;39083 -1;36086 -1;40182 -1;38740 -1;39565 -1;39588 -1;40685 -1;44210 -1;44437 -1;44456 -1;44667 -1;39492 -1;45341 -1;41723 -1;45545 -1;42185 -1;46250 -1;43008 -1;46324 -1;46383 -1;46424 -1;46446 -1;46596 -1;46653 -1;46756 -1;46772 -1;46849 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13783 B15936.0;26903 B15936.72;31499 B15936.76;29567 B15936.68;34184 B15936.61;33268 B15936.9;39083 B15936.10;36086 B15936.11;40182 B15936.12;38740 B15936.78;39565 B15936.39;39588 B15936.40;40685 B15936.41;44210 B15936.13;44437 B15936.14;44456 B15936.15;44667 B15936.16;39492 B15936.54;45341 B15936.77;41723 B15936.56;45545 B15936.57;42185 B15936.25;46250 B15936.64;43008 B15936.27;46324 B15936.28;46383 B15936.79;46424 B15936.47;46446 B15936.69;46596 B15936.49;46653 B15936.29;46756 B15936.30;46772 B15936.31;46849 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13781 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-898489) 67108864, degreeTerms% "13781 1;13782 -1;36783 -1;38539 -1;38586 -1;44942 -1;37409 -1;41599 -1;41621 -1;45393 -1;39440 -1;41654 -1;45302 -1;45513 -1;42140 -1;42966 -1;46215 -1;46295 -1;39492 -1;45341 -1;41723 -1;45545 -1;42185 -1;46250 -1;43008 -1;46324 -1;46383 -1;46424 -1;46446 -1;46596 -1;46653 -1;46756 -1;46772 -1;46849 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13782 B15936.0;36783 B15936.50;38539 B15936.51;38586 B15936.52;44942 B15936.53;37409 B15936.17;41599 B15936.63;41621 B15936.19;45393 B15936.20;39440 B15936.42;41654 B15936.43;45302 B15936.83;45513 B15936.45;42140 B15936.21;42966 B15936.22;46215 B15936.23;46295 B15936.24;39492 B15936.54;45341 B15936.77;41723 B15936.56;45545 B15936.57;42185 B15936.25;46250 B15936.64;43008 B15936.27;46324 B15936.28;46383 B15936.79;46424 B15936.47;46446 B15936.69;46596 B15936.49;46653 B15936.29;46756 B15936.30;46772 B15936.31;46849 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13788 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-879857) 67108864, degreeTerms% "13788 1;13794 -1;23046 -1;24010 -1;29306 -1;34016 -1;29532 -1;34158 -1;36056 -1;40152 -1;31493 -1;34181 -1;39082 -1;40180 -1;39567 -1;40686 -1;44438 -1;44668 -1;38541 -1;44943 -1;41602 -1;45394 -1;41659 -1;45515 -1;42968 -1;46296 -1;45306 -1;45543 -1;46233 -1;46323 -1;46425 -1;46597 -1;46757 -1;46850 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13794 B15936.0;23046 B15936.58;24010 B15936.59;29306 B15936.2;34016 B15936.4;29532 B15936.35;34158 B15936.37;36056 B15936.6;40152 B15936.8;31493 B15936.76;34181 B15936.61;39082 B15936.10;40180 B15936.12;39567 B15936.39;40686 B15936.41;44438 B15936.14;44668 B15936.16;38541 B15936.51;44943 B15936.53;41602 B15936.63;45394 B15936.20;41659 B15936.43;45515 B15936.45;42968 B15936.22;46296 B15936.24;45306 B15936.77;45543 B15936.57;46233 B15936.26;46323 B15936.28;46425 B15936.80;46597 B15936.81;46757 B15936.30;46850 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13788 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-277607) 16777216, degreeTerms% "13788 1;13793 -1;23067 -1;24010 -1;29330 -1;34016 -1;31514 -1;34158 -1;39104 -1;40152 -1;29552 -1;34181 -1;36075 -1;40180 -1;39586 -1;40686 -1;44455 -1;44668 -1;38584 -1;44943 -1;41603 -1;45394 -1;45325 -1;45515 -1;46218 -1;46296 -1;41698 -1;45543 -1;42996 -1;46323 -1;46445 -1;46597 -1;46771 -1;46850 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13793 B15936.0;23067 B15936.66;24010 B15936.59;29330 B15936.3;34016 B15936.4;31514 B15936.36;34158 B15936.37;39104 B15936.7;40152 B15936.8;29552 B15936.68;34181 B15936.61;36075 B15936.11;40180 B15936.12;39586 B15936.40;40686 B15936.41;44455 B15936.15;44668 B15936.16;38584 B15936.52;44943 B15936.53;41603 B15936.19;45394 B15936.20;45325 B15936.44;45515 B15936.45;46218 B15936.23;46296 B15936.24;41698 B15936.56;45543 B15936.57;42996 B15936.27;46323 B15936.28;46445 B15936.69;46597 B15936.81;46771 B15936.31;46850 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16032

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13788 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-245081) 16777216, degreeTerms% "13788 1;13792 -1;25938 -1;29306 -1;29330 -1;34016 -1;33266 -1;36056 -1;39104 -1;40152 -1;33238 -1;39082 -1;36075 -1;40180 -1;44211 -1;44438 -1;44455 -1;44668 -1;37410 -1;41602 -1;41603 -1;45394 -1;42182 -1;42968 -1;46218 -1;46296 -1;42143 -1;46233 -1;42996 -1;46323 -1;46654 -1;46757 -1;46771 -1;46850 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13792 B15936.0;25938 B15936.87;29306 B15936.2;29330 B15936.3;34016 B15936.4;33266 B15936.5;36056 B15936.6;39104 B15936.7;40152 B15936.8;33238 B15936.9;39082 B15936.10;36075 B15936.11;40180 B15936.12;44211 B15936.13;44438 B15936.14;44455 B15936.15;44668 B15936.16;37410 B15936.84;41602 B15936.63;41603 B15936.19;45394 B15936.20;42182 B15936.21;42968 B15936.22;46218 B15936.23;46296 B15936.24;42143 B15936.25;46233 B15936.26;42996 B15936.27;46323 B15936.28;46654 B15936.29;46757 B15936.30;46771 B15936.31;46850 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13788 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-957857) 67108864, degreeTerms% "13788 1;13791 -1;26898 -1;29532 -1;31514 -1;34158 -1;33266 -1;36056 -1;39104 -1;40152 -1;38742 -1;39567 -1;39586 -1;40686 -1;44211 -1;44438 -1;44455 -1;44668 -1;39485 -1;41659 -1;45325 -1;45515 -1;42182 -1;42968 -1;46218 -1;46296 -1;46384 -1;46425 -1;46445 -1;46597 -1;46654 -1;46757 -1;46771 -1;46850 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13791 B15936.0;26898 B15936.34;29532 B15936.35;31514 B15936.36;34158 B15936.37;33266 B15936.5;36056 B15936.6;39104 B15936.7;40152 B15936.8;38742 B15936.85;39567 B15936.39;39586 B15936.40;40686 B15936.41;44211 B15936.13;44438 B15936.14;44455 B15936.15;44668 B15936.16;39485 B15936.42;41659 B15936.43;45325 B15936.44;45515 B15936.45;42182 B15936.21;42968 B15936.22;46218 B15936.23;46296 B15936.24;46384 B15936.86;46425 B15936.80;46445 B15936.69;46597 B15936.81;46654 B15936.29;46757 B15936.30;46771 B15936.31;46850 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13788 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1268101) 67108864, degreeTerms% "13788 1;13790 -1;26858 -1;31493 -1;29552 -1;34181 -1;33238 -1;39082 -1;36075 -1;40180 -1;38742 -1;39567 -1;39586 -1;40686 -1;44211 -1;44438 -1;44455 -1;44668 -1;39441 -1;45306 -1;41698 -1;45543 -1;42143 -1;46233 -1;42996 -1;46323 -1;46384 -1;46425 -1;46445 -1;46597 -1;46654 -1;46757 -1;46771 -1;46850 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13790 B15936.0;26858 B15936.72;31493 B15936.76;29552 B15936.68;34181 B15936.61;33238 B15936.9;39082 B15936.10;36075 B15936.11;40180 B15936.12;38742 B15936.85;39567 B15936.39;39586 B15936.40;40686 B15936.41;44211 B15936.13;44438 B15936.14;44455 B15936.15;44668 B15936.16;39441 B15936.54;45306 B15936.77;41698 B15936.56;45543 B15936.57;42143 B15936.25;46233 B15936.26;42996 B15936.27;46323 B15936.28;46384 B15936.86;46425 B15936.80;46445 B15936.69;46597 B15936.81;46654 B15936.29;46757 B15936.30;46771 B15936.31;46850 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13788 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1805665) 67108864, degreeTerms% "13788 1;13789 -1;36785 -1;38541 -1;38584 -1;44943 -1;37410 -1;41602 -1;41603 -1;45394 -1;39485 -1;41659 -1;45325 -1;45515 -1;42182 -1;42968 -1;46218 -1;46296 -1;39441 -1;45306 -1;41698 -1;45543 -1;42143 -1;46233 -1;42996 -1;46323 -1;46384 -1;46425 -1;46445 -1;46597 -1;46654 -1;46757 -1;46771 -1;46850 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13789 B15936.0;36785 B15936.50;38541 B15936.51;38584 B15936.52;44943 B15936.53;37410 B15936.84;41602 B15936.63;41603 B15936.19;45394 B15936.20;39485 B15936.42;41659 B15936.43;45325 B15936.44;45515 B15936.45;42182 B15936.21;42968 B15936.22;46218 B15936.23;46296 B15936.24;39441 B15936.54;45306 B15936.77;41698 B15936.56;45543 B15936.57;42143 B15936.25;46233 B15936.26;42996 B15936.27;46323 B15936.28;46384 B15936.86;46425 B15936.80;46445 B15936.69;46597 B15936.81;46654 B15936.29;46757 B15936.30;46771 B15936.31;46850 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13795 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1060869) 67108864, degreeTerms% "13795 1;13801 -1;23047 -1;24011 -1;29310 -1;34018 -1;29528 -1;34156 -1;36058 -1;40154 -1;31494 -1;34182 -1;39085 -1;40184 -1;39564 -1;40684 -1;44439 -1;44669 -1;38543 -1;44944 -1;41604 -1;45395 -1;41657 -1;45514 -1;42970 -1;46297 -1;45333 -1;45544 -1;46251 -1;46325 -1;46424 -1;46596 -1;46758 -1;46851 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13801 B15936.0;23047 B15936.58;24011 B15936.59;29310 B15936.2;34018 B15936.4;29528 B15936.35;34156 B15936.37;36058 B15936.6;40154 B15936.8;31494 B15936.76;34182 B15936.61;39085 B15936.10;40184 B15936.12;39564 B15936.39;40684 B15936.41;44439 B15936.14;44669 B15936.16;38543 B15936.51;44944 B15936.53;41604 B15936.63;45395 B15936.20;41657 B15936.43;45514 B15936.45;42970 B15936.22;46297 B15936.24;45333 B15936.77;45544 B15936.57;46251 B15936.64;46325 B15936.28;46424 B15936.80;46596 B15936.81;46758 B15936.30;46851 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13795 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-119453) 4194304, degreeTerms% "13795 1;13800 -1;23069 -1;24011 -1;29345 -1;34018 -1;31510 -1;34156 -1;39106 -1;40154 -1;29557 -1;34182 -1;36092 -1;40184 -1;39585 -1;40684 -1;44457 -1;44669 -1;38588 -1;44944 -1;41634 -1;45395 -1;45323 -1;45514 -1;46221 -1;46297 -1;41716 -1;45544 -1;43015 -1;46325 -1;46444 -1;46596 -1;46773 -1;46851 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13800 B15936.0;23069 B15936.66;24011 B15936.59;29345 B15936.3;34018 B15936.4;31510 B15936.67;34156 B15936.37;39106 B15936.7;40154 B15936.8;29557 B15936.68;34182 B15936.61;36092 B15936.11;40184 B15936.12;39585 B15936.40;40684 B15936.41;44457 B15936.15;44669 B15936.16;38588 B15936.52;44944 B15936.53;41634 B15936.19;45395 B15936.20;45323 B15936.44;45514 B15936.45;46221 B15936.23;46297 B15936.24;41716 B15936.56;45544 B15936.57;43015 B15936.27;46325 B15936.28;46444 B15936.69;46596 B15936.81;46773 B15936.31;46851 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13795 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-814869) 67108864, degreeTerms% "13795 1;13799 -1;25956 -1;29310 -1;29345 -1;34018 -1;33287 -1;36058 -1;39106 -1;40154 -1;33289 -1;39085 -1;36092 -1;40184 -1;44213 -1;44439 -1;44457 -1;44669 -1;37428 -1;41604 -1;41634 -1;45395 -1;42203 -1;42970 -1;46221 -1;46297 -1;42206 -1;46251 -1;43015 -1;46325 -1;46655 -1;46758 -1;46773 -1;46851 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13799 B15936.0;25956 B15936.1;29310 B15936.2;29345 B15936.3;34018 B15936.4;33287 B15936.5;36058 B15936.6;39106 B15936.7;40154 B15936.8;33289 B15936.9;39085 B15936.10;36092 B15936.11;40184 B15936.12;44213 B15936.13;44439 B15936.14;44457 B15936.15;44669 B15936.16;37428 B15936.17;41604 B15936.63;41634 B15936.19;45395 B15936.20;42203 B15936.21;42970 B15936.22;46221 B15936.23;46297 B15936.24;42206 B15936.25;46251 B15936.64;43015 B15936.27;46325 B15936.28;46655 B15936.29;46758 B15936.30;46773 B15936.31;46851 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13795 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2542961) 67108864, degreeTerms% "13795 1;13798 -1;26865 -1;29528 -1;31510 -1;34156 -1;33287 -1;36058 -1;39106 -1;40154 -1;38728 -1;39564 -1;39585 -1;40684 -1;44213 -1;44439 -1;44457 -1;44669 -1;39461 -1;41657 -1;45323 -1;45514 -1;42203 -1;42970 -1;46221 -1;46297 -1;46368 -1;46424 -1;46444 -1;46596 -1;46655 -1;46758 -1;46773 -1;46851 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13798 B15936.0;26865 B15936.34;29528 B15936.35;31510 B15936.67;34156 B15936.37;33287 B15936.5;36058 B15936.6;39106 B15936.7;40154 B15936.8;38728 B15936.78;39564 B15936.39;39585 B15936.40;40684 B15936.41;44213 B15936.13;44439 B15936.14;44457 B15936.15;44669 B15936.16;39461 B15936.42;41657 B15936.43;45323 B15936.44;45514 B15936.45;42203 B15936.21;42970 B15936.22;46221 B15936.23;46297 B15936.24;46368 B15936.79;46424 B15936.80;46444 B15936.69;46596 B15936.81;46655 B15936.29;46758 B15936.30;46773 B15936.31;46851 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13795 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-273423) 16777216, degreeTerms% "13795 1;13797 -1;26867 -1;31494 -1;29557 -1;34182 -1;33289 -1;39085 -1;36092 -1;40184 -1;38728 -1;39564 -1;39585 -1;40684 -1;44213 -1;44439 -1;44457 -1;44669 -1;39462 -1;45333 -1;41716 -1;45544 -1;42206 -1;46251 -1;43015 -1;46325 -1;46368 -1;46424 -1;46444 -1;46596 -1;46655 -1;46758 -1;46773 -1;46851 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13797 B15936.0;26867 B15936.72;31494 B15936.76;29557 B15936.68;34182 B15936.61;33289 B15936.9;39085 B15936.10;36092 B15936.11;40184 B15936.12;38728 B15936.78;39564 B15936.39;39585 B15936.40;40684 B15936.41;44213 B15936.13;44439 B15936.14;44457 B15936.15;44669 B15936.16;39462 B15936.54;45333 B15936.77;41716 B15936.56;45544 B15936.57;42206 B15936.25;46251 B15936.64;43015 B15936.27;46325 B15936.28;46368 B15936.79;46424 B15936.80;46444 B15936.69;46596 B15936.81;46655 B15936.29;46758 B15936.30;46773 B15936.31;46851 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13795 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-526343) 16777216, degreeTerms% "13795 1;13796 -1;36789 -1;38543 -1;38588 -1;44944 -1;37428 -1;41604 -1;41634 -1;45395 -1;39461 -1;41657 -1;45323 -1;45514 -1;42203 -1;42970 -1;46221 -1;46297 -1;39462 -1;45333 -1;41716 -1;45544 -1;42206 -1;46251 -1;43015 -1;46325 -1;46368 -1;46424 -1;46444 -1;46596 -1;46655 -1;46758 -1;46773 -1;46851 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13796 B15936.0;36789 B15936.50;38543 B15936.51;38588 B15936.52;44944 B15936.53;37428 B15936.17;41604 B15936.63;41634 B15936.19;45395 B15936.20;39461 B15936.42;41657 B15936.43;45323 B15936.44;45514 B15936.45;42203 B15936.21;42970 B15936.22;46221 B15936.23;46297 B15936.24;39462 B15936.54;45333 B15936.77;41716 B15936.56;45544 B15936.57;42206 B15936.25;46251 B15936.64;43015 B15936.27;46325 B15936.28;46368 B15936.79;46424 B15936.80;46444 B15936.69;46596 B15936.81;46655 B15936.29;46758 B15936.30;46773 B15936.31;46851 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13802 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-246161) 16777216, degreeTerms% "13802 1;13808 -1;23070 -1;24012 -1;29326 -1;34019 -1;29548 -1;34185 -1;36070 -1;40185 -1;31515 -1;34194 -1;39113 -1;40194 -1;39595 -1;40689 -1;44459 -1;44673 -1;38595 -1;44962 -1;41595 -1;45403 -1;41692 -1;45555 -1;42991 -1;46326 -1;45340 -1;45560 -1;46247 -1;46329 -1;46447 -1;46598 -1;46774 -1;46852 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13808 B15936.0;23070 B15936.58;24012 B15936.59;29326 B15936.2;34019 B15936.4;29548 B15936.35;34185 B15936.37;36070 B15936.6;40185 B15936.8;31515 B15936.60;34194 B15936.61;39113 B15936.10;40194 B15936.12;39595 B15936.39;40689 B15936.41;44459 B15936.14;44673 B15936.16;38595 B15936.51;44962 B15936.53;41595 B15936.18;45403 B15936.20;41692 B15936.43;45555 B15936.45;42991 B15936.22;46326 B15936.24;45340 B15936.55;45560 B15936.57;46247 B15936.26;46329 B15936.28;46447 B15936.47;46598 B15936.49;46774 B15936.30;46852 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13802 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-209771) 16777216, degreeTerms% "13802 1;13807 -1;23073 -1;24012 -1;29332 -1;34019 -1;31500 -1;34185 -1;39108 -1;40185 -1;29568 -1;34194 -1;36081 -1;40194 -1;39602 -1;40689 -1;44463 -1;44673 -1;38604 -1;44962 -1;41617 -1;45403 -1;45296 -1;45555 -1;46225 -1;46326 -1;41722 -1;45560 -1;43005 -1;46329 -1;46450 -1;46598 -1;46777 -1;46852 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13807 B15936.0;23073 B15936.66;24012 B15936.59;29332 B15936.3;34019 B15936.4;31500 B15936.67;34185 B15936.37;39108 B15936.7;40185 B15936.8;29568 B15936.68;34194 B15936.61;36081 B15936.11;40194 B15936.12;39602 B15936.40;40689 B15936.41;44463 B15936.15;44673 B15936.16;38604 B15936.52;44962 B15936.53;41617 B15936.19;45403 B15936.20;45296 B15936.83;45555 B15936.45;46225 B15936.23;46326 B15936.24;41722 B15936.56;45560 B15936.57;43005 B15936.27;46329 B15936.28;46450 B15936.69;46598 B15936.49;46777 B15936.31;46852 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13802 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-717527) 67108864, degreeTerms% "13802 1;13806 -1;25931 -1;29326 -1;29332 -1;34019 -1;33227 -1;36070 -1;39108 -1;40185 -1;33260 -1;39113 -1;36081 -1;40194 -1;44216 -1;44459 -1;44463 -1;44673 -1;37406 -1;41595 -1;41617 -1;45403 -1;42132 -1;42991 -1;46225 -1;46326 -1;42178 -1;46247 -1;43005 -1;46329 -1;46656 -1;46774 -1;46777 -1;46852 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13806 B15936.0;25931 B15936.1;29326 B15936.2;29332 B15936.3;34019 B15936.4;33227 B15936.5;36070 B15936.6;39108 B15936.7;40185 B15936.8;33260 B15936.9;39113 B15936.10;36081 B15936.11;40194 B15936.12;44216 B15936.13;44459 B15936.14;44463 B15936.15;44673 B15936.16;37406 B15936.17;41595 B15936.18;41617 B15936.19;45403 B15936.20;42132 B15936.21;42991 B15936.22;46225 B15936.23;46326 B15936.24;42178 B15936.25;46247 B15936.26;43005 B15936.27;46329 B15936.28;46656 B15936.29;46774 B15936.30;46777 B15936.31;46852 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13802 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-66543) 8388608, degreeTerms% "13802 1;13805 -1;26850 -1;29548 -1;31500 -1;34185 -1;33227 -1;36070 -1;39108 -1;40185 -1;38735 -1;39595 -1;39602 -1;40689 -1;44216 -1;44459 -1;44463 -1;44673 -1;39436 -1;41692 -1;45296 -1;45555 -1;42132 -1;42991 -1;46225 -1;46326 -1;46379 -1;46447 -1;46450 -1;46598 -1;46656 -1;46774 -1;46777 -1;46852 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13805 B15936.0;26850 B15936.34;29548 B15936.35;31500 B15936.67;34185 B15936.37;33227 B15936.5;36070 B15936.6;39108 B15936.7;40185 B15936.8;38735 B15936.78;39595 B15936.39;39602 B15936.40;40689 B15936.41;44216 B15936.13;44459 B15936.14;44463 B15936.15;44673 B15936.16;39436 B15936.42;41692 B15936.43;45296 B15936.83;45555 B15936.45;42132 B15936.21;42991 B15936.22;46225 B15936.23;46326 B15936.24;46379 B15936.79;46447 B15936.47;46450 B15936.69;46598 B15936.49;46656 B15936.29;46774 B15936.30;46777 B15936.31;46852 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13802 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-668115) 67108864, degreeTerms% "13802 1;13804 -1;26904 -1;31515 -1;29568 -1;34194 -1;33260 -1;39113 -1;36081 -1;40194 -1;38735 -1;39595 -1;39602 -1;40689 -1;44216 -1;44459 -1;44463 -1;44673 -1;39513 -1;45340 -1;41722 -1;45560 -1;42178 -1;46247 -1;43005 -1;46329 -1;46379 -1;46447 -1;46450 -1;46598 -1;46656 -1;46774 -1;46777 -1;46852 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13804 B15936.0;26904 B15936.72;31515 B15936.60;29568 B15936.68;34194 B15936.61;33260 B15936.9;39113 B15936.10;36081 B15936.11;40194 B15936.12;38735 B15936.78;39595 B15936.39;39602 B15936.40;40689 B15936.41;44216 B15936.13;44459 B15936.14;44463 B15936.15;44673 B15936.16;39513 B15936.54;45340 B15936.55;41722 B15936.56;45560 B15936.57;42178 B15936.25;46247 B15936.26;43005 B15936.27;46329 B15936.28;46379 B15936.79;46447 B15936.47;46450 B15936.69;46598 B15936.49;46656 B15936.29;46774 B15936.30;46777 B15936.31;46852 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13802 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-11275) 1048576, degreeTerms% "13802 1;13803 -1;36804 -1;38595 -1;38604 -1;44962 -1;37406 -1;41595 -1;41617 -1;45403 -1;39436 -1;41692 -1;45296 -1;45555 -1;42132 -1;42991 -1;46225 -1;46326 -1;39513 -1;45340 -1;41722 -1;45560 -1;42178 -1;46247 -1;43005 -1;46329 -1;46379 -1;46447 -1;46450 -1;46598 -1;46656 -1;46774 -1;46777 -1;46852 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13803 B15936.0;36804 B15936.50;38595 B15936.51;38604 B15936.52;44962 B15936.53;37406 B15936.17;41595 B15936.18;41617 B15936.19;45403 B15936.20;39436 B15936.42;41692 B15936.43;45296 B15936.83;45555 B15936.45;42132 B15936.21;42991 B15936.22;46225 B15936.23;46326 B15936.24;39513 B15936.54;45340 B15936.55;41722 B15936.56;45560 B15936.57;42178 B15936.25;46247 B15936.26;43005 B15936.27;46329 B15936.28;46379 B15936.79;46447 B15936.47;46450 B15936.69;46598 B15936.49;46656 B15936.29;46774 B15936.30;46777 B15936.31;46852 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13809 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-349517) 67108864, degreeTerms% "13809 1;13813 -1;23071 -1;24013 -1;29327 -1;34020 -1;29553 -1;34188 -2;36072 -1;40187 -2;31506 -1;39109 -1;39597 -1;40691 -1;44460 -1;44674 -1;38597 -1;44963 -1;41597 -1;45404 -1;41697 -1;45557 -2;42993 -1;46327 -2;45305 -1;46228 -1;46449 -1;46599 -1;46775 -1;46853 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13813 B15936.33;23071 B15936.58;24013 B15936.59;29327 B15936.2;34020 B15936.4;29553 B15936.35;34188 B15936.37;36072 B15936.6;40187 B15936.8;31506 B15936.76;34188 B15936.61;39109 B15936.10;40187 B15936.12;39597 B15936.39;40691 B15936.41;44460 B15936.14;44674 B15936.16;38597 B15936.51;44963 B15936.53;41597 B15936.18;45404 B15936.20;41697 B15936.43;45557 B15936.45;42993 B15936.22;46327 B15936.24;45305 B15936.77;45557 B15936.57;46228 B15936.26;46327 B15936.28;46449 B15936.47;46599 B15936.88;46775 B15936.30;46853 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13809 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-349517) 67108864, degreeTerms% "13809 1;13813 -1;23071 -1;24013 -1;29327 -1;34020 -1;31506 -1;34188 -2;39109 -1;40187 -2;29553 -1;36072 -1;39597 -1;40691 -1;44460 -1;44674 -1;38597 -1;44963 -1;41597 -1;45404 -1;45305 -1;45557 -2;46228 -1;46327 -2;41697 -1;42993 -1;46449 -1;46599 -1;46775 -1;46853 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13813 B15936.33;23071 B15936.58;24013 B15936.59;29327 B15936.2;34020 B15936.4;29553 B15936.35;34188 B15936.37;36072 B15936.6;40187 B15936.8;31506 B15936.76;34188 B15936.61;39109 B15936.10;40187 B15936.12;39597 B15936.39;40691 B15936.41;44460 B15936.14;44674 B15936.16;38597 B15936.51;44963 B15936.53;41597 B15936.18;45404 B15936.20;41697 B15936.43;45557 B15936.45;42993 B15936.22;46327 B15936.24;45305 B15936.77;45557 B15936.57;46228 B15936.26;46327 B15936.28;46449 B15936.47;46599 B15936.88;46775 B15936.30;46853 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13809 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1852293) 67108864, degreeTerms% "13809 1;13812 -1;25932 -1;29327 -2;34020 -1;33230 -2;36072 -2;39109 -2;40187 -2;44217 -1;44460 -2;44674 -1;37407 -1;41597 -2;45404 -1;42136 -2;42993 -2;46228 -2;46327 -2;46657 -1;46775 -2;46853 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13812 B15936.0;25932 B15936.1;29327 B15936.2;29327 B15936.3;34020 B15936.4;33230 B15936.5;36072 B15936.6;39109 B15936.7;40187 B15936.8;33230 B15936.9;39109 B15936.10;36072 B15936.11;40187 B15936.12;44217 B15936.13;44460 B15936.14;44460 B15936.15;44674 B15936.16;37407 B15936.17;41597 B15936.18;41597 B15936.19;45404 B15936.20;42136 B15936.21;42993 B15936.22;46228 B15936.23;46327 B15936.24;42136 B15936.25;46228 B15936.26;42993 B15936.27;46327 B15936.28;46657 B15936.29;46775 B15936.30;46775 B15936.31;46853 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13809 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-389705) 33554432, degreeTerms% "13809 1;13811 -1;26859 -1;29553 -1;31506 -1;34188 -1;33230 -1;36072 -1;39109 -1;40187 -1;38737 -1;39597 -2;40691 -1;44217 -1;44460 -2;44674 -1;39447 -1;41697 -1;45305 -1;45557 -1;42136 -1;42993 -1;46228 -1;46327 -1;46381 -1;46449 -2;46599 -1;46657 -1;46775 -2;46853 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13811 B15936.33;26859 B15936.34;29553 B15936.35;31506 B15936.67;34188 B15936.37;33230 B15936.5;36072 B15936.6;39109 B15936.7;40187 B15936.8;38737 B15936.78;39597 B15936.39;39597 B15936.40;40691 B15936.41;44217 B15936.13;44460 B15936.14;44460 B15936.15;44674 B15936.16;39447 B15936.42;41697 B15936.43;45305 B15936.83;45557 B15936.45;42136 B15936.21;42993 B15936.22;46228 B15936.23;46327 B15936.24;46381 B15936.79;46449 B15936.47;46449 B15936.48;46599 B15936.88;46657 B15936.29;46775 B15936.30;46775 B15936.31;46853 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13809 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-389705) 33554432, degreeTerms% "13809 1;13811 -1;26859 -1;31506 -1;29553 -1;34188 -1;33230 -1;39109 -1;36072 -1;40187 -1;38737 -1;39597 -2;40691 -1;44217 -1;44460 -2;44674 -1;39447 -1;45305 -1;41697 -1;45557 -1;42136 -1;46228 -1;42993 -1;46327 -1;46381 -1;46449 -2;46599 -1;46657 -1;46775 -2;46853 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13811 B15936.33;26859 B15936.34;29553 B15936.35;31506 B15936.67;34188 B15936.37;33230 B15936.5;36072 B15936.6;39109 B15936.7;40187 B15936.8;38737 B15936.78;39597 B15936.39;39597 B15936.40;40691 B15936.41;44217 B15936.13;44460 B15936.14;44460 B15936.15;44674 B15936.16;39447 B15936.42;41697 B15936.43;45305 B15936.83;45557 B15936.45;42136 B15936.21;42993 B15936.22;46228 B15936.23;46327 B15936.24;46381 B15936.79;46449 B15936.47;46449 B15936.48;46599 B15936.88;46657 B15936.29;46775 B15936.30;46775 B15936.31;46853 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13809 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-781573) 8388608, degreeTerms% "13809 1;13810 -1;36805 -1;38597 -2;44963 -1;37407 -1;41597 -2;45404 -1;39447 -2;41697 -2;45305 -2;45557 -2;42136 -2;42993 -2;46228 -2;46327 -2;46381 -1;46449 -2;46599 -1;46657 -1;46775 -2;46853 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13810 B15936.0;36805 B15936.50;38597 B15936.51;38597 B15936.52;44963 B15936.53;37407 B15936.17;41597 B15936.18;41597 B15936.19;45404 B15936.20;39447 B15936.42;41697 B15936.43;45305 B15936.83;45557 B15936.45;42136 B15936.21;42993 B15936.22;46228 B15936.23;46327 B15936.24;39447 B15936.54;45305 B15936.77;41697 B15936.56;45557 B15936.57;42136 B15936.25;46228 B15936.26;42993 B15936.27;46327 B15936.28;46381 B15936.79;46449 B15936.47;46449 B15936.48;46599 B15936.88;46657 B15936.29;46775 B15936.30;46775 B15936.31;46853 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13814 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-282417) 16777216, degreeTerms% "13814 1;13820 -1;23072 -1;24014 -1;29331 -1;34022 -1;29549 -1;34186 -1;36074 -1;40189 -1;31511 -1;34191 -1;39115 -1;40196 -1;39591 -1;40688 -1;44461 -1;44677 -1;38599 -1;44964 -1;41606 -1;45405 -1;41695 -1;45556 -1;42995 -1;46328 -1;45332 -1;45559 -1;46249 -1;46330 -1;46448 -1;46599 -1;46776 -1;46854 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13820 B15936.0;23072 B15936.58;24014 B15936.59;29331 B15936.2;34022 B15936.4;29549 B15936.35;34186 B15936.37;36074 B15936.6;40189 B15936.8;31511 B15936.76;34191 B15936.61;39115 B15936.10;40196 B15936.12;39591 B15936.39;40688 B15936.41;44461 B15936.14;44677 B15936.16;38599 B15936.51;44964 B15936.53;41606 B15936.18;45405 B15936.20;41695 B15936.43;45556 B15936.45;42995 B15936.22;46328 B15936.24;45332 B15936.77;45559 B15936.57;46249 B15936.26;46330 B15936.28;46448 B15936.80;46599 B15936.81;46776 B15936.30;46854 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13814 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-32529) 1048576, degreeTerms% "13814 1;13819 -1;23074 -1;24014 -1;29336 -1;34022 -1;31501 -1;34186 -1;39111 -1;40189 -1;29558 -1;34191 -1;36084 -1;40196 -1;39593 -1;40688 -1;44465 -1;44677 -1;38606 -1;44964 -1;41624 -1;45405 -1;45299 -1;45556 -1;46231 -1;46328 -1;41715 -1;45559 -1;43007 -1;46330 -1;46449 -1;46599 -1;46778 -1;46854 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13819 B15936.0;23074 B15936.66;24014 B15936.59;29336 B15936.3;34022 B15936.4;31501 B15936.67;34186 B15936.37;39111 B15936.7;40189 B15936.8;29558 B15936.68;34191 B15936.61;36084 B15936.11;40196 B15936.12;39593 B15936.40;40688 B15936.41;44465 B15936.15;44677 B15936.16;38606 B15936.52;44964 B15936.53;41624 B15936.19;45405 B15936.20;45299 B15936.83;45556 B15936.45;46231 B15936.23;46328 B15936.24;41715 B15936.56;45559 B15936.57;43007 B15936.27;46330 B15936.28;46449 B15936.69;46599 B15936.81;46778 B15936.31;46854 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13814 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-919003) 67108864, degreeTerms% "13814 1;13818 -1;25939 -1;29331 -1;29336 -1;34022 -1;33233 -1;36074 -1;39111 -1;40189 -1;33263 -1;39115 -1;36084 -1;40196 -1;44219 -1;44461 -1;44465 -1;44677 -1;37415 -1;41606 -1;41624 -1;45405 -1;42139 -1;42995 -1;46231 -1;46328 -1;42181 -1;46249 -1;43007 -1;46330 -1;46658 -1;46776 -1;46778 -1;46854 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13818 B15936.0;25939 B15936.1;29331 B15936.2;29336 B15936.3;34022 B15936.4;33233 B15936.5;36074 B15936.6;39111 B15936.7;40189 B15936.8;33263 B15936.9;39115 B15936.10;36084 B15936.11;40196 B15936.12;44219 B15936.13;44461 B15936.14;44465 B15936.15;44677 B15936.16;37415 B15936.17;41606 B15936.18;41624 B15936.19;45405 B15936.20;42139 B15936.21;42995 B15936.22;46231 B15936.23;46328 B15936.24;42181 B15936.25;46249 B15936.26;43007 B15936.27;46330 B15936.28;46658 B15936.29;46776 B15936.30;46778 B15936.31;46854 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13814 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-423851) 33554432, degreeTerms% "13814 1;13817 -1;26851 -1;29549 -1;31501 -1;34186 -1;33233 -1;36074 -1;39111 -1;40189 -1;38724 -1;39591 -1;39593 -1;40688 -1;44219 -1;44461 -1;44465 -1;44677 -1;39438 -1;41695 -1;45299 -1;45556 -1;42139 -1;42995 -1;46231 -1;46328 -1;46366 -1;46448 -1;46449 -1;46599 -1;46658 -1;46776 -1;46778 -1;46854 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13817 B15936.0;26851 B15936.34;29549 B15936.35;31501 B15936.67;34186 B15936.37;33233 B15936.5;36074 B15936.6;39111 B15936.7;40189 B15936.8;38724 B15936.78;39591 B15936.39;39593 B15936.40;40688 B15936.41;44219 B15936.13;44461 B15936.14;44465 B15936.15;44677 B15936.16;39438 B15936.42;41695 B15936.43;45299 B15936.83;45556 B15936.45;42139 B15936.21;42995 B15936.22;46231 B15936.23;46328 B15936.24;46366 B15936.79;46448 B15936.80;46449 B15936.69;46599 B15936.81;46658 B15936.29;46776 B15936.30;46778 B15936.31;46854 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13814 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1333379) 67108864, degreeTerms% "13814 1;13816 -1;26868 -1;31511 -1;29558 -1;34191 -1;33263 -1;39115 -1;36084 -1;40196 -1;38724 -1;39591 -1;39593 -1;40688 -1;44219 -1;44461 -1;44465 -1;44677 -1;39468 -1;45332 -1;41715 -1;45559 -1;42181 -1;46249 -1;43007 -1;46330 -1;46366 -1;46448 -1;46449 -1;46599 -1;46658 -1;46776 -1;46778 -1;46854 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13816 B15936.0;26868 B15936.72;31511 B15936.76;29558 B15936.68;34191 B15936.61;33263 B15936.9;39115 B15936.10;36084 B15936.11;40196 B15936.12;38724 B15936.78;39591 B15936.39;39593 B15936.40;40688 B15936.41;44219 B15936.13;44461 B15936.14;44465 B15936.15;44677 B15936.16;39468 B15936.54;45332 B15936.77;41715 B15936.56;45559 B15936.57;42181 B15936.25;46249 B15936.26;43007 B15936.27;46330 B15936.28;46366 B15936.79;46448 B15936.80;46449 B15936.69;46599 B15936.81;46658 B15936.29;46776 B15936.30;46778 B15936.31;46854 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13814 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-224847) 8388608, degreeTerms% "13814 1;13815 -1;36809 -1;38599 -1;38606 -1;44964 -1;37415 -1;41606 -1;41624 -1;45405 -1;39438 -1;41695 -1;45299 -1;45556 -1;42139 -1;42995 -1;46231 -1;46328 -1;39468 -1;45332 -1;41715 -1;45559 -1;42181 -1;46249 -1;43007 -1;46330 -1;46366 -1;46448 -1;46449 -1;46599 -1;46658 -1;46776 -1;46778 -1;46854 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13815 B15936.0;36809 B15936.50;38599 B15936.51;38606 B15936.52;44964 B15936.53;37415 B15936.17;41606 B15936.18;41624 B15936.19;45405 B15936.20;39438 B15936.42;41695 B15936.43;45299 B15936.83;45556 B15936.45;42139 B15936.21;42995 B15936.22;46231 B15936.23;46328 B15936.24;39468 B15936.54;45332 B15936.77;41715 B15936.56;45559 B15936.57;42181 B15936.25;46249 B15936.26;43007 B15936.27;46330 B15936.28;46366 B15936.79;46448 B15936.80;46449 B15936.69;46599 B15936.81;46658 B15936.29;46776 B15936.30;46778 B15936.31;46854 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13821 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-900511) 67108864, degreeTerms% "13821 1;13825 -1;23075 -1;24015 -1;29346 -1;34025 -1;29554 -1;34189 -2;36090 -1;40199 -2;31507 -1;39120 -1;39590 -1;40687 -1;44468 -1;44678 -1;38609 -1;44965 -1;41635 -1;45406 -1;41713 -1;45558 -2;43014 -1;46331 -2;45329 -1;46254 -1;46447 -1;46598 -1;46779 -1;46855 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13825 B15936.33;23075 B15936.58;24015 B15936.59;29346 B15936.2;34025 B15936.4;29554 B15936.35;34189 B15936.37;36090 B15936.6;40199 B15936.8;31507 B15936.76;34189 B15936.61;39120 B15936.10;40199 B15936.12;39590 B15936.39;40687 B15936.41;44468 B15936.14;44678 B15936.16;38609 B15936.51;44965 B15936.53;41635 B15936.63;45406 B15936.20;41713 B15936.43;45558 B15936.45;43014 B15936.22;46331 B15936.24;45329 B15936.77;45558 B15936.57;46254 B15936.26;46331 B15936.28;46447 B15936.80;46598 B15936.81;46779 B15936.30;46855 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13821 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-900511) 67108864, degreeTerms% "13821 1;13825 -1;23075 -1;24015 -1;29346 -1;34025 -1;31507 -1;34189 -2;39120 -1;40199 -2;29554 -1;36090 -1;39590 -1;40687 -1;44468 -1;44678 -1;38609 -1;44965 -1;41635 -1;45406 -1;45329 -1;45558 -2;46254 -1;46331 -2;41713 -1;43014 -1;46447 -1;46598 -1;46779 -1;46855 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13825 B15936.33;23075 B15936.58;24015 B15936.59;29346 B15936.2;34025 B15936.4;29554 B15936.35;34189 B15936.37;36090 B15936.6;40199 B15936.8;31507 B15936.76;34189 B15936.61;39120 B15936.10;40199 B15936.12;39590 B15936.39;40687 B15936.41;44468 B15936.14;44678 B15936.16;38609 B15936.51;44965 B15936.53;41635 B15936.63;45406 B15936.20;41713 B15936.43;45558 B15936.45;43014 B15936.22;46331 B15936.24;45329 B15936.77;45558 B15936.57;46254 B15936.26;46331 B15936.28;46447 B15936.80;46598 B15936.81;46779 B15936.30;46855 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13821 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-125057) 33554432, degreeTerms% "13821 1;13824 -1;25957 -1;29346 -2;34025 -1;33284 -2;36090 -2;39120 -2;40199 -2;44225 -1;44468 -2;44678 -1;37439 -1;41635 -2;45406 -1;42202 -2;43014 -2;46254 -2;46331 -2;46659 -1;46779 -2;46855 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13824 B15936.0;25957 B15936.1;29346 B15936.2;29346 B15936.3;34025 B15936.4;33284 B15936.5;36090 B15936.6;39120 B15936.7;40199 B15936.8;33284 B15936.9;39120 B15936.10;36090 B15936.11;40199 B15936.12;44225 B15936.13;44468 B15936.14;44468 B15936.15;44678 B15936.16;37439 B15936.17;41635 B15936.63;41635 B15936.74;45406 B15936.20;42202 B15936.21;43014 B15936.22;46254 B15936.23;46331 B15936.24;42202 B15936.25;46254 B15936.26;43014 B15936.27;46331 B15936.28;46659 B15936.29;46779 B15936.30;46779 B15936.31;46855 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13821 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1346815) 67108864, degreeTerms% "13821 1;13823 -1;26860 -1;29554 -1;31507 -1;34189 -1;33284 -1;36090 -1;39120 -1;40199 -1;38722 -1;39590 -2;40687 -1;44225 -1;44468 -2;44678 -1;39459 -1;41713 -1;45329 -1;45558 -1;42202 -1;43014 -1;46254 -1;46331 -1;46364 -1;46447 -2;46598 -1;46659 -1;46779 -2;46855 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13823 B15936.33;26860 B15936.34;29554 B15936.35;31507 B15936.67;34189 B15936.37;33284 B15936.5;36090 B15936.6;39120 B15936.7;40199 B15936.8;38722 B15936.78;39590 B15936.39;39590 B15936.40;40687 B15936.41;44225 B15936.13;44468 B15936.14;44468 B15936.15;44678 B15936.16;39459 B15936.42;41713 B15936.43;45329 B15936.83;45558 B15936.45;42202 B15936.21;43014 B15936.22;46254 B15936.23;46331 B15936.24;46364 B15936.79;46447 B15936.80;46447 B15936.69;46598 B15936.81;46659 B15936.29;46779 B15936.30;46779 B15936.31;46855 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows16048
end
