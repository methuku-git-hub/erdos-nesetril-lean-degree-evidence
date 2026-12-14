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
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17856
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P028
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P072
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076
public import ENReplay.Keys.P077
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191
public import ENReplay.Keys.P071

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows17920

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15683 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1226139) 67108864, degreeTerms% "15683 1;15687 -1;30745 -1;34580 -2;36755 -1;37815 -2;42763 -4;43485 -2;43066 -1;47032 -2;47224 -1;40536 -1;46012 -2;47287 -1;43261 -2;47486 -4;47699 -2;43601 -1;47774 -2;47842 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15687 B17856.0;30745 B17856.61;34580 B17856.62;34580 B17856.2;36755 B17856.4;37815 B17856.34;42763 B17856.36;42763 B17856.6;43485 B17856.8;37815 B17856.50;42763 B17856.52;42763 B17856.10;43485 B17856.12;43066 B17856.38;47032 B17856.40;47032 B17856.14;47224 B17856.16;40536 B17856.58;46012 B17856.60;46012 B17856.18;47287 B17856.20;43261 B17856.42;47486 B17856.73;47486 B17856.94;47699 B17856.24;43261 B17856.54;47486 B17856.74;47486 B17856.75;47699 B17856.28;43601 B17856.46;47774 B17856.77;47774 B17856.97;47842 B17856.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15683 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-952877) 67108864, degreeTerms% "15683 1;15686 -1;31213 -1;34580 -1;34618 -1;36755 -1;40144 -2;42763 -2;42809 -2;43485 -2;46289 -1;47032 -1;47083 -1;47224 -1;44405 -1;46012 -1;46094 -1;47287 -1;46730 -2;47486 -2;47524 -2;47699 -2;47642 -1;47774 -1;47795 -1;47842 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15686 B17856.69;31213 B17856.63;34580 B17856.62;34618 B17856.3;36755 B17856.4;40144 B17856.35;42763 B17856.36;42809 B17856.7;43485 B17856.8;40144 B17856.51;42763 B17856.52;42809 B17856.64;43485 B17856.12;46289 B17856.39;47032 B17856.40;47083 B17856.15;47224 B17856.16;44405 B17856.59;46012 B17856.60;46094 B17856.19;47287 B17856.20;46730 B17856.43;47486 B17856.73;47524 B17856.23;47699 B17856.24;46730 B17856.55;47486 B17856.74;47524 B17856.65;47699 B17856.28;47642 B17856.47;47774 B17856.77;47795 B17856.31;47842 B17856.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-952877) 67108864, degreeTerms% "15683 1;15686 -1;31213 -1;34580 -1;34618 -1;36755 -1;40144 -2;42763 -2;42809 -2;43485 -2;46289 -1;47032 -1;47083 -1;47224 -1;44405 -1;46012 -1;46094 -1;47287 -1;46730 -2;47486 -2;47524 -2;47699 -2;47642 -1;47774 -1;47795 -1;47842 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15683 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-900047) 67108864, degreeTerms% "15683 1;15685 -1;36963 -1;37815 -1;40144 -2;42763 -2;42809 -1;43485 -1;40624 -1;43066 -1;46289 -2;47032 -2;47083 -1;47224 -1;40738 -1;43261 -1;46730 -2;47486 -2;47524 -1;47699 -1;43428 -1;43601 -1;47642 -2;47774 -2;47795 -1;47842 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15685 B17856.68;36963 B17856.33;37815 B17856.34;40144 B17856.35;42763 B17856.36;40144 B17856.5;42763 B17856.6;42809 B17856.7;43485 B17856.8;40624 B17856.37;43066 B17856.38;46289 B17856.39;47032 B17856.40;46289 B17856.13;47032 B17856.14;47083 B17856.15;47224 B17856.16;40738 B17856.41;43261 B17856.42;46730 B17856.43;47486 B17856.73;46730 B17856.21;47486 B17856.94;47524 B17856.23;47699 B17856.24;43428 B17856.45;43601 B17856.46;47642 B17856.47;47774 B17856.77;47642 B17856.29;47774 B17856.97;47795 B17856.31;47842 B17856.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-900047) 67108864, degreeTerms% "15683 1;15685 -1;36963 -1;37815 -1;40144 -2;42763 -2;42809 -1;43485 -1;40624 -1;43066 -1;46289 -2;47032 -2;47083 -1;47224 -1;40738 -1;43261 -1;46730 -2;47486 -2;47524 -1;47699 -1;43428 -1;43601 -1;47642 -2;47774 -2;47795 -1;47842 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15683 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-336145) 16777216, degreeTerms% "15683 1;15684 -1;38035 -1;40536 -1;44405 -2;46012 -2;46094 -1;47287 -1;40738 -2;43261 -2;46730 -4;47486 -4;47524 -2;47699 -2;43428 -1;43601 -1;47642 -2;47774 -2;47795 -1;47842 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15684 B17856.0;38035 B17856.57;40536 B17856.58;44405 B17856.59;46012 B17856.60;44405 B17856.17;46012 B17856.18;46094 B17856.19;47287 B17856.20;40738 B17856.41;43261 B17856.42;46730 B17856.43;47486 B17856.73;46730 B17856.21;47486 B17856.94;47524 B17856.23;47699 B17856.24;40738 B17856.53;43261 B17856.54;46730 B17856.55;47486 B17856.74;46730 B17856.25;47486 B17856.75;47524 B17856.65;47699 B17856.28;43428 B17856.45;43601 B17856.46;47642 B17856.47;47774 B17856.77;47642 B17856.29;47774 B17856.97;47795 B17856.31;47842 B17856.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15688 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-588735) 67108864, degreeTerms% "15688 1;15693 -1;30746 -1;34581 -1;34591 -1;36757 -1;37806 -2;42760 -2;42778 -2;43486 -2;43053 -1;47033 -1;47042 -1;47225 -1;40538 -1;46015 -1;46032 -1;47291 -1;43245 -2;47485 -2;47493 -2;47702 -2;43593 -1;47762 -1;47763 -1;47843 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15693 B17856.0;30746 B17856.61;34581 B17856.62;34591 B17856.2;36757 B17856.4;37806 B17856.34;42760 B17856.36;42778 B17856.6;43486 B17856.8;37806 B17856.50;42760 B17856.52;42778 B17856.10;43486 B17856.12;43053 B17856.38;47033 B17856.40;47042 B17856.14;47225 B17856.16;40538 B17856.58;46015 B17856.60;46032 B17856.18;47291 B17856.20;43245 B17856.42;47485 B17856.73;47493 B17856.22;47702 B17856.24;43245 B17856.54;47485 B17856.74;47493 B17856.26;47702 B17856.28;43593 B17856.46;47762 B17856.48;47763 B17856.30;47843 B17856.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15688 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-187805) 67108864, degreeTerms% "15688 1;15692 -1;31214 -1;34581 -1;34622 -1;36757 -1;40138 -2;42760 -2;42812 -2;43486 -2;46283 -1;47033 -1;47086 -1;47225 -1;44410 -1;46015 -1;46101 -1;47291 -1;46704 -2;47485 -2;47529 -2;47702 -2;47610 -1;47762 -1;47797 -1;47843 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15692 B17856.0;31214 B17856.63;34581 B17856.62;34622 B17856.3;36757 B17856.4;40138 B17856.35;42760 B17856.36;42812 B17856.7;43486 B17856.8;40138 B17856.51;42760 B17856.52;42812 B17856.64;43486 B17856.12;46283 B17856.39;47033 B17856.40;47086 B17856.15;47225 B17856.16;44410 B17856.59;46015 B17856.60;46101 B17856.19;47291 B17856.20;46704 B17856.43;47485 B17856.73;47529 B17856.23;47702 B17856.24;46704 B17856.55;47485 B17856.74;47529 B17856.65;47702 B17856.28;47610 B17856.47;47762 B17856.48;47797 B17856.31;47843 B17856.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15688 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-207591) 33554432, degreeTerms% "15688 1;15691 -1;31244 -1;34591 -1;34622 -1;36757 -1;40178 -2;42778 -2;42812 -2;43486 -2;46304 -1;47042 -1;47086 -1;47225 -1;44453 -1;46032 -1;46101 -1;47291 -1;46709 -2;47493 -2;47529 -2;47702 -2;47611 -1;47763 -1;47797 -1;47843 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15691 B17856.0;31244 B17856.1;34591 B17856.2;34622 B17856.3;36757 B17856.4;40178 B17856.5;42778 B17856.6;42812 B17856.7;43486 B17856.8;40178 B17856.9;42778 B17856.10;42812 B17856.64;43486 B17856.12;46304 B17856.13;47042 B17856.14;47086 B17856.15;47225 B17856.16;44453 B17856.17;46032 B17856.18;46101 B17856.19;47291 B17856.20;46709 B17856.21;47493 B17856.22;47529 B17856.23;47702 B17856.24;46709 B17856.25;47493 B17856.26;47529 B17856.65;47702 B17856.28;47611 B17856.29;47763 B17856.30;47797 B17856.31;47843 B17856.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15688 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-116033) 16777216, degreeTerms% "15688 1;15690 -1;36936 -1;37806 -1;40138 -1;42760 -1;40178 -1;42778 -1;42812 -1;43486 -1;40590 -1;43053 -1;46283 -1;47033 -1;46304 -1;47042 -1;47086 -1;47225 -1;40707 -1;43245 -1;46704 -1;47485 -1;46709 -1;47493 -1;47529 -1;47702 -1;43392 -1;43593 -1;47610 -1;47762 -1;47611 -1;47763 -1;47797 -1;47843 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15690 B17856.68;36936 B17856.33;37806 B17856.34;40138 B17856.35;42760 B17856.36;40178 B17856.5;42778 B17856.6;42812 B17856.7;43486 B17856.8;40590 B17856.37;43053 B17856.38;46283 B17856.39;47033 B17856.40;46304 B17856.13;47042 B17856.14;47086 B17856.15;47225 B17856.16;40707 B17856.41;43245 B17856.42;46704 B17856.43;47485 B17856.73;46709 B17856.21;47493 B17856.22;47529 B17856.23;47702 B17856.24;43392 B17856.45;43593 B17856.46;47610 B17856.47;47762 B17856.48;47611 B17856.29;47763 B17856.30;47797 B17856.31;47843 B17856.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-116033) 16777216, degreeTerms% "15688 1;15690 -1;36936 -1;37806 -1;40138 -1;42760 -1;40178 -1;42778 -1;42812 -1;43486 -1;40590 -1;43053 -1;46283 -1;47033 -1;46304 -1;47042 -1;47086 -1;47225 -1;40707 -1;43245 -1;46704 -1;47485 -1;46709 -1;47493 -1;47529 -1;47702 -1;43392 -1;43593 -1;47610 -1;47762 -1;47611 -1;47763 -1;47797 -1;47843 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15688 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-9423) 16777216, degreeTerms% "15688 1;15689 -1;38040 -1;40538 -1;44410 -1;46015 -1;44453 -1;46032 -1;46101 -1;47291 -1;40707 -2;43245 -2;46704 -2;47485 -2;46709 -2;47493 -2;47529 -2;47702 -2;43392 -1;43593 -1;47610 -1;47762 -1;47611 -1;47763 -1;47797 -1;47843 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15689 B17856.0;38040 B17856.57;40538 B17856.58;44410 B17856.59;46015 B17856.60;44453 B17856.17;46032 B17856.18;46101 B17856.19;47291 B17856.20;40707 B17856.41;43245 B17856.42;46704 B17856.43;47485 B17856.73;46709 B17856.21;47493 B17856.22;47529 B17856.23;47702 B17856.24;40707 B17856.53;43245 B17856.54;46704 B17856.55;47485 B17856.74;46709 B17856.25;47493 B17856.26;47529 B17856.65;47702 B17856.28;43392 B17856.45;43593 B17856.46;47610 B17856.47;47762 B17856.48;47611 B17856.29;47763 B17856.30;47797 B17856.31;47843 B17856.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15694 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-898743) 67108864, degreeTerms% "15694 1;15698 -1;30747 -1;34592 -2;36758 -1;37803 -2;42775 -4;43487 -2;43050 -1;47044 -2;47226 -1;40544 -1;46039 -2;47292 -1;43242 -2;47489 -4;47706 -2;43591 -1;47759 -2;47844 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15698 B17856.0;30747 B17856.61;34592 B17856.62;34592 B17856.2;36758 B17856.4;37803 B17856.34;42775 B17856.36;42775 B17856.6;43487 B17856.8;37803 B17856.50;42775 B17856.52;42775 B17856.10;43487 B17856.12;43050 B17856.38;47044 B17856.40;47044 B17856.14;47226 B17856.16;40544 B17856.58;46039 B17856.60;46039 B17856.18;47292 B17856.72;43242 B17856.42;47489 B17856.44;47489 B17856.22;47706 B17856.24;43242 B17856.54;47489 B17856.56;47489 B17856.26;47706 B17856.28;43591 B17856.46;47759 B17856.48;47759 B17856.30;47844 B17856.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15694 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-389171) 33554432, degreeTerms% "15694 1;15697 -1;31245 -1;34592 -1;34634 -1;36758 -1;40172 -2;42775 -2;42819 -2;43487 -2;46298 -1;47044 -1;47097 -1;47226 -1;44471 -1;46039 -1;46139 -1;47292 -1;46702 -2;47489 -2;47548 -2;47706 -2;47607 -1;47759 -1;47798 -1;47844 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15697 B17856.69;31245 B17856.63;34592 B17856.62;34634 B17856.3;36758 B17856.4;40172 B17856.35;42775 B17856.36;42819 B17856.7;43487 B17856.8;40172 B17856.51;42775 B17856.52;42819 B17856.64;43487 B17856.12;46298 B17856.39;47044 B17856.40;47097 B17856.15;47226 B17856.16;44471 B17856.59;46039 B17856.60;46139 B17856.19;47292 B17856.72;46702 B17856.43;47489 B17856.44;47548 B17856.23;47706 B17856.24;46702 B17856.55;47489 B17856.56;47548 B17856.65;47706 B17856.28;47607 B17856.66;47759 B17856.48;47798 B17856.31;47844 B17856.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-389171) 33554432, degreeTerms% "15694 1;15697 -1;31245 -1;34592 -1;34634 -1;36758 -1;40172 -2;42775 -2;42819 -2;43487 -2;46298 -1;47044 -1;47097 -1;47226 -1;44471 -1;46039 -1;46139 -1;47292 -1;46702 -2;47489 -2;47548 -2;47706 -2;47607 -1;47759 -1;47798 -1;47844 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15694 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-281453) 16777216, degreeTerms% "15694 1;15696 -1;36930 -1;37803 -1;40172 -2;42775 -2;42819 -1;43487 -1;40584 -1;43050 -1;46298 -2;47044 -2;47097 -1;47226 -1;40703 -1;43242 -1;46702 -2;47489 -2;47548 -1;47706 -1;43387 -1;43591 -1;47607 -2;47759 -2;47798 -1;47844 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15696 B17856.68;36930 B17856.33;37803 B17856.34;40172 B17856.35;42775 B17856.36;40172 B17856.5;42775 B17856.6;42819 B17856.7;43487 B17856.8;40584 B17856.37;43050 B17856.38;46298 B17856.39;47044 B17856.40;46298 B17856.13;47044 B17856.14;47097 B17856.15;47226 B17856.16;40703 B17856.41;43242 B17856.42;46702 B17856.43;47489 B17856.44;46702 B17856.21;47489 B17856.22;47548 B17856.23;47706 B17856.24;43387 B17856.45;43591 B17856.46;47607 B17856.66;47759 B17856.48;47607 B17856.67;47759 B17856.30;47798 B17856.31;47844 B17856.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17936

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15694 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-281453) 16777216, degreeTerms% "15694 1;15696 -1;36930 -1;37803 -1;40172 -2;42775 -2;42819 -1;43487 -1;40584 -1;43050 -1;46298 -2;47044 -2;47097 -1;47226 -1;40703 -1;43242 -1;46702 -2;47489 -2;47548 -1;47706 -1;43387 -1;43591 -1;47607 -2;47759 -2;47798 -1;47844 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15696 B17856.68;36930 B17856.33;37803 B17856.34;40172 B17856.35;42775 B17856.36;40172 B17856.5;42775 B17856.6;42819 B17856.7;43487 B17856.8;40584 B17856.37;43050 B17856.38;46298 B17856.39;47044 B17856.40;46298 B17856.13;47044 B17856.14;47097 B17856.15;47226 B17856.16;40703 B17856.41;43242 B17856.42;46702 B17856.43;47489 B17856.44;46702 B17856.21;47489 B17856.22;47548 B17856.23;47706 B17856.24;43387 B17856.45;43591 B17856.46;47607 B17856.66;47759 B17856.48;47607 B17856.67;47759 B17856.30;47798 B17856.31;47844 B17856.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15694 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1046963) 67108864, degreeTerms% "15694 1;15695 -1;38059 -1;40544 -1;44471 -2;46039 -2;46139 -1;47292 -1;40703 -2;43242 -2;46702 -4;47489 -4;47548 -2;47706 -2;43387 -1;43591 -1;47607 -2;47759 -2;47798 -1;47844 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15695 B17856.0;38059 B17856.57;40544 B17856.58;44471 B17856.59;46039 B17856.60;44471 B17856.17;46039 B17856.18;46139 B17856.19;47292 B17856.72;40703 B17856.41;43242 B17856.42;46702 B17856.43;47489 B17856.44;46702 B17856.21;47489 B17856.22;47548 B17856.23;47706 B17856.24;40703 B17856.53;43242 B17856.54;46702 B17856.55;47489 B17856.56;46702 B17856.25;47489 B17856.26;47548 B17856.65;47706 B17856.28;43387 B17856.45;43591 B17856.46;47607 B17856.66;47759 B17856.48;47607 B17856.67;47759 B17856.30;47798 B17856.31;47844 B17856.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15699 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4524761) 67108864, degreeTerms% "15699 1;15703 -1;31246 -1;34635 -1;34643 -1;36759 -1;40276 -2;42825 -2;42832 -2;43489 -2;46332 -1;47101 -1;47110 -1;47228 -1;44527 -1;46140 -1;46161 -1;47294 -1;46983 -2;47552 -2;47560 -2;47708 -2;47738 -1;47799 -1;47806 -1;47845 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15703 B17856.98;31246 B17856.99;34635 B17856.100;34643 B17856.101;36759 B17856.102;40276 B17856.103;42825 B17856.104;42832 B17856.105;43489 B17856.106;40276 B17856.107;42825 B17856.108;42832 B17856.109;43489 B17856.110;46332 B17856.111;47101 B17856.112;47110 B17856.113;47228 B17856.114;44527 B17856.115;46140 B17856.116;46161 B17856.117;47294 B17856.118;46983 B17856.119;47552 B17856.120;47560 B17856.121;47708 B17856.122;46983 B17856.123;47552 B17856.124;47560 B17856.125;47708 B17856.126;47738 B17856.127;47799 B17856.128;47806 B17856.129;47845 B17856.130"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-4524761) 67108864, degreeTerms% "15699 1;15703 -1;31246 -1;34635 -1;34643 -1;36759 -1;40276 -2;42825 -2;42832 -2;43489 -2;46332 -1;47101 -1;47110 -1;47228 -1;44527 -1;46140 -1;46161 -1;47294 -1;46983 -2;47552 -2;47560 -2;47708 -2;47738 -1;47799 -1;47806 -1;47845 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15699 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4440011) 67108864, degreeTerms% "15699 1;15702 -1;31277 -1;34643 -2;36759 -1;40332 -2;42832 -4;43489 -2;46351 -1;47110 -2;47228 -1;44564 -1;46161 -2;47294 -1;47044 -2;47560 -4;47708 -2;47759 -1;47806 -2;47845 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15702 B17856.131;31277 B17856.132;34643 B17856.101;34643 B17856.133;36759 B17856.102;40332 B17856.134;42832 B17856.105;42832 B17856.135;43489 B17856.106;40332 B17856.136;42832 B17856.109;42832 B17856.137;43489 B17856.110;46351 B17856.138;47110 B17856.113;47110 B17856.139;47228 B17856.114;44564 B17856.140;46161 B17856.117;46161 B17856.141;47294 B17856.118;47044 B17856.142;47560 B17856.121;47560 B17856.143;47708 B17856.122;47044 B17856.144;47560 B17856.125;47560 B17856.145;47708 B17856.126;47759 B17856.146;47806 B17856.129;47806 B17856.147;47845 B17856.130"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15699 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1145009) 33554432, degreeTerms% "15699 1;15701 -1;37998 -1;40276 -2;42825 -1;40332 -1;42832 -2;43489 -1;44592 -1;46332 -2;47101 -1;46351 -1;47110 -2;47228 -1;44711 -1;46983 -2;47552 -1;47044 -1;47560 -2;47708 -1;47192 -1;47738 -2;47799 -1;47759 -1;47806 -2;47845 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15701 B17856.148;37998 B17856.149;40276 B17856.103;40276 B17856.150;42825 B17856.104;40332 B17856.134;42832 B17856.105;42832 B17856.135;43489 B17856.106;44592 B17856.151;46332 B17856.111;46332 B17856.152;47101 B17856.112;46351 B17856.138;47110 B17856.113;47110 B17856.139;47228 B17856.114;44711 B17856.153;46983 B17856.119;46983 B17856.154;47552 B17856.120;47044 B17856.142;47560 B17856.121;47560 B17856.143;47708 B17856.122;47192 B17856.155;47738 B17856.127;47738 B17856.156;47799 B17856.128;47759 B17856.146;47806 B17856.129;47806 B17856.147;47845 B17856.130"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1145009) 33554432, degreeTerms% "15699 1;15701 -1;37998 -1;40276 -2;42825 -1;40332 -1;42832 -2;43489 -1;44592 -1;46332 -2;47101 -1;46351 -1;47110 -2;47228 -1;44711 -1;46983 -2;47552 -1;47044 -1;47560 -2;47708 -1;47192 -1;47738 -2;47799 -1;47759 -1;47806 -2;47845 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15699 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2027531) 33554432, degreeTerms% "15699 1;15700 -1;43692 -1;44527 -2;46140 -1;44564 -1;46161 -2;47294 -1;44711 -2;46983 -4;47552 -2;47044 -2;47560 -4;47708 -2;47192 -1;47738 -2;47799 -1;47759 -1;47806 -2;47845 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15700 B17856.131;43692 B17856.157;44527 B17856.115;44527 B17856.158;46140 B17856.116;44564 B17856.140;46161 B17856.117;46161 B17856.141;47294 B17856.118;44711 B17856.153;46983 B17856.119;46983 B17856.154;47552 B17856.120;47044 B17856.142;47560 B17856.121;47560 B17856.143;47708 B17856.122;44711 B17856.159;46983 B17856.123;46983 B17856.160;47552 B17856.124;47044 B17856.144;47560 B17856.125;47560 B17856.145;47708 B17856.126;47192 B17856.155;47738 B17856.127;47738 B17856.156;47799 B17856.128;47759 B17856.146;47806 B17856.129;47806 B17856.147;47845 B17856.130"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15704 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3119531) 67108864, degreeTerms% "15704 1;15708 -1;31247 -1;34636 -2;36760 -1;40277 -2;42826 -4;43490 -2;46333 -1;47102 -2;47229 -1;44528 -1;46142 -2;47295 -1;46984 -2;47553 -4;47709 -2;47739 -1;47800 -2;47846 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15708 B17856.131;31247 B17856.99;34636 B17856.100;34636 B17856.101;36760 B17856.102;40277 B17856.103;42826 B17856.104;42826 B17856.105;43490 B17856.106;40277 B17856.107;42826 B17856.108;42826 B17856.109;43490 B17856.110;46333 B17856.111;47102 B17856.112;47102 B17856.113;47229 B17856.114;44528 B17856.115;46142 B17856.116;46142 B17856.117;47295 B17856.118;46984 B17856.119;47553 B17856.120;47553 B17856.121;47709 B17856.122;46984 B17856.123;47553 B17856.124;47553 B17856.125;47709 B17856.126;47739 B17856.127;47800 B17856.128;47800 B17856.129;47846 B17856.130"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15704 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-370235) 16777216, degreeTerms% "15704 1;15707 -1;31251 -1;34636 -1;34647 -1;36760 -1;40285 -2;42826 -2;42837 -2;43490 -2;46337 -1;47102 -1;47114 -1;47229 -1;44534 -1;46142 -1;46164 -1;47295 -1;46994 -2;47553 -2;47565 -2;47709 -2;47743 -1;47800 -1;47810 -1;47846 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15707 B17856.161;31251 B17856.162;34636 B17856.100;34647 B17856.133;36760 B17856.102;40285 B17856.150;42826 B17856.104;42837 B17856.135;43490 B17856.106;40285 B17856.163;42826 B17856.108;42837 B17856.137;43490 B17856.110;46337 B17856.152;47102 B17856.112;47114 B17856.139;47229 B17856.114;44534 B17856.158;46142 B17856.116;46164 B17856.141;47295 B17856.118;46994 B17856.154;47553 B17856.120;47565 B17856.143;47709 B17856.122;46994 B17856.160;47553 B17856.124;47565 B17856.145;47709 B17856.126;47743 B17856.156;47800 B17856.128;47810 B17856.147;47846 B17856.130"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-370235) 16777216, degreeTerms% "15704 1;15707 -1;31251 -1;34636 -1;34647 -1;36760 -1;40285 -2;42826 -2;42837 -2;43490 -2;46337 -1;47102 -1;47114 -1;47229 -1;44534 -1;46142 -1;46164 -1;47295 -1;46994 -2;47553 -2;47565 -2;47709 -2;47743 -1;47800 -1;47810 -1;47846 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15704 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-911679) 33554432, degreeTerms% "15704 1;15706 -1;37999 -1;40277 -1;40285 -2;42826 -2;42837 -1;43490 -1;44593 -1;46333 -1;46337 -2;47102 -2;47114 -1;47229 -1;44712 -1;46984 -1;46994 -2;47553 -2;47565 -1;47709 -1;47193 -1;47739 -1;47743 -2;47800 -2;47810 -1;47846 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15706 B17856.148;37999 B17856.149;40277 B17856.103;40285 B17856.150;42826 B17856.104;40285 B17856.134;42826 B17856.105;42837 B17856.135;43490 B17856.106;44593 B17856.151;46333 B17856.111;46337 B17856.152;47102 B17856.112;46337 B17856.138;47102 B17856.113;47114 B17856.139;47229 B17856.114;44712 B17856.153;46984 B17856.119;46994 B17856.154;47553 B17856.120;46994 B17856.142;47553 B17856.121;47565 B17856.143;47709 B17856.122;47193 B17856.155;47739 B17856.127;47743 B17856.156;47800 B17856.128;47743 B17856.146;47800 B17856.129;47810 B17856.147;47846 B17856.130"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-911679) 33554432, degreeTerms% "15704 1;15706 -1;37999 -1;40277 -1;40285 -2;42826 -2;42837 -1;43490 -1;44593 -1;46333 -1;46337 -2;47102 -2;47114 -1;47229 -1;44712 -1;46984 -1;46994 -2;47553 -2;47565 -1;47709 -1;47193 -1;47739 -1;47743 -2;47800 -2;47810 -1;47846 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15704 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-759237) 33554432, degreeTerms% "15704 1;15705 -1;43693 -1;44528 -1;44534 -2;46142 -2;46164 -1;47295 -1;44712 -2;46984 -2;46994 -4;47553 -4;47565 -2;47709 -2;47193 -1;47739 -1;47743 -2;47800 -2;47810 -1;47846 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15705 B17856.131;43693 B17856.157;44528 B17856.115;44534 B17856.158;46142 B17856.116;44534 B17856.140;46142 B17856.117;46164 B17856.141;47295 B17856.118;44712 B17856.153;46984 B17856.119;46994 B17856.154;47553 B17856.120;46994 B17856.142;47553 B17856.121;47565 B17856.143;47709 B17856.122;44712 B17856.159;46984 B17856.123;46994 B17856.160;47553 B17856.124;46994 B17856.144;47553 B17856.125;47565 B17856.145;47709 B17856.126;47193 B17856.155;47739 B17856.127;47743 B17856.156;47800 B17856.128;47743 B17856.146;47800 B17856.129;47810 B17856.147;47846 B17856.130"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15709 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2569255) 67108864, degreeTerms% "15709 1;15715 -1;31248 -1;34637 -1;34644 -1;36761 -1;40266 -1;42826 -1;42833 -1;43491 -1;40278 -1;42827 -1;42834 -1;43492 -1;46334 -1;47103 -1;47111 -1;47230 -1;44529 -1;46143 -1;46162 -1;47296 -1;46962 -1;47553 -1;47561 -1;47710 -1;46985 -1;47555 -1;47564 -1;47711 -1;47741 -1;47801 -1;47808 -1;47847 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15715 B17856.131;31248 B17856.99;34637 B17856.100;34644 B17856.101;36761 B17856.102;40266 B17856.103;42826 B17856.164;42833 B17856.105;43491 B17856.106;40278 B17856.107;42827 B17856.108;42834 B17856.109;43492 B17856.110;46334 B17856.111;47103 B17856.112;47111 B17856.113;47230 B17856.114;44529 B17856.115;46143 B17856.116;46162 B17856.117;47296 B17856.165;46962 B17856.119;47553 B17856.166;47561 B17856.121;47710 B17856.122;46985 B17856.123;47555 B17856.124;47564 B17856.125;47711 B17856.167;47741 B17856.127;47801 B17856.128;47808 B17856.129;47847 B17856.130"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15709 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3928915) 67108864, degreeTerms% "15709 1;15714 -1;31252 -1;34637 -1;34651 -1;36761 -1;40281 -1;42826 -1;42842 -1;43491 -1;40286 -1;42827 -1;42843 -1;43492 -1;46338 -1;47103 -1;47118 -1;47230 -1;44535 -1;46143 -1;46169 -1;47296 -1;46987 -1;47553 -1;47570 -1;47710 -1;46995 -1;47555 -1;47572 -1;47711 -1;47744 -1;47801 -1;47814 -1;47847 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15714 B17856.131;31252 B17856.162;34637 B17856.100;34651 B17856.133;36761 B17856.102;40281 B17856.150;42826 B17856.164;42842 B17856.135;43491 B17856.106;40286 B17856.163;42827 B17856.108;42843 B17856.137;43492 B17856.110;46338 B17856.152;47103 B17856.112;47118 B17856.139;47230 B17856.114;44535 B17856.158;46143 B17856.116;46169 B17856.141;47296 B17856.165;46987 B17856.154;47553 B17856.166;47570 B17856.143;47710 B17856.122;46995 B17856.160;47555 B17856.124;47572 B17856.145;47711 B17856.167;47744 B17856.156;47801 B17856.128;47814 B17856.147;47847 B17856.130"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17952

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15709 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-282877) 8388608, degreeTerms% "15709 1;15713 -1;31278 -1;34644 -1;34651 -1;36761 -1;40318 -1;42833 -1;42842 -1;43491 -1;40333 -1;42834 -1;42843 -1;43492 -1;46352 -1;47111 -1;47118 -1;47230 -1;44565 -1;46162 -1;46169 -1;47296 -1;47021 -1;47561 -1;47570 -1;47710 -1;47045 -1;47564 -1;47572 -1;47711 -1;47760 -1;47808 -1;47814 -1;47847 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15713 B17856.131;31278 B17856.132;34644 B17856.101;34651 B17856.133;36761 B17856.102;40318 B17856.134;42833 B17856.105;42842 B17856.135;43491 B17856.106;40333 B17856.136;42834 B17856.109;42843 B17856.137;43492 B17856.110;46352 B17856.138;47111 B17856.113;47118 B17856.139;47230 B17856.114;44565 B17856.140;46162 B17856.117;46169 B17856.141;47296 B17856.165;47021 B17856.142;47561 B17856.121;47570 B17856.143;47710 B17856.122;47045 B17856.144;47564 B17856.125;47572 B17856.145;47711 B17856.167;47760 B17856.146;47808 B17856.129;47814 B17856.147;47847 B17856.130"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15709 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1942845) 33554432, degreeTerms% "15709 1;15712 -1;37983 -1;40266 -1;40281 -1;42826 -1;40318 -1;42833 -1;42842 -1;43491 -1;44584 -1;46334 -1;46338 -1;47103 -1;46352 -1;47111 -1;47118 -1;47230 -1;44686 -1;46962 -1;46987 -1;47553 -1;47021 -1;47561 -1;47570 -1;47710 -1;47178 -1;47741 -1;47744 -1;47801 -1;47760 -1;47808 -1;47814 -1;47847 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15712 B17856.131;37983 B17856.149;40266 B17856.103;40281 B17856.150;42826 B17856.164;40318 B17856.134;42833 B17856.105;42842 B17856.135;43491 B17856.106;44584 B17856.151;46334 B17856.111;46338 B17856.152;47103 B17856.112;46352 B17856.138;47111 B17856.113;47118 B17856.139;47230 B17856.114;44686 B17856.153;46962 B17856.119;46987 B17856.154;47553 B17856.166;47021 B17856.142;47561 B17856.121;47570 B17856.143;47710 B17856.122;47178 B17856.155;47741 B17856.127;47744 B17856.156;47801 B17856.128;47760 B17856.146;47808 B17856.129;47814 B17856.147;47847 B17856.130"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15709 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2488093) 67108864, degreeTerms% "15709 1;15711 -1;38000 -1;40278 -1;40286 -1;42827 -1;40333 -1;42834 -1;42843 -1;43492 -1;44584 -1;46334 -1;46338 -1;47103 -1;46352 -1;47111 -1;47118 -1;47230 -1;44713 -1;46985 -1;46995 -1;47555 -1;47045 -1;47564 -1;47572 -1;47711 -1;47178 -1;47741 -1;47744 -1;47801 -1;47760 -1;47808 -1;47814 -1;47847 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15711 B17856.131;38000 B17856.168;40278 B17856.107;40286 B17856.163;42827 B17856.108;40333 B17856.136;42834 B17856.109;42843 B17856.137;43492 B17856.110;44584 B17856.151;46334 B17856.111;46338 B17856.152;47103 B17856.112;46352 B17856.138;47111 B17856.113;47118 B17856.139;47230 B17856.114;44713 B17856.159;46985 B17856.123;46995 B17856.160;47555 B17856.124;47045 B17856.144;47564 B17856.125;47572 B17856.145;47711 B17856.167;47178 B17856.155;47741 B17856.127;47744 B17856.156;47801 B17856.128;47760 B17856.146;47808 B17856.129;47814 B17856.147;47847 B17856.130"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15709 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3008241) 67108864, degreeTerms% "15709 1;15710 -1;43694 -1;44529 -1;44535 -1;46143 -1;44565 -1;46162 -1;46169 -1;47296 -1;44686 -1;46962 -1;46987 -1;47553 -1;47021 -1;47561 -1;47570 -1;47710 -1;44713 -1;46985 -1;46995 -1;47555 -1;47045 -1;47564 -1;47572 -1;47711 -1;47178 -1;47741 -1;47744 -1;47801 -1;47760 -1;47808 -1;47814 -1;47847 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15710 B17856.131;43694 B17856.157;44529 B17856.115;44535 B17856.158;46143 B17856.116;44565 B17856.140;46162 B17856.117;46169 B17856.141;47296 B17856.165;44686 B17856.153;46962 B17856.119;46987 B17856.154;47553 B17856.166;47021 B17856.142;47561 B17856.121;47570 B17856.143;47710 B17856.122;44713 B17856.159;46985 B17856.123;46995 B17856.160;47555 B17856.124;47045 B17856.144;47564 B17856.125;47572 B17856.145;47711 B17856.167;47178 B17856.155;47741 B17856.127;47744 B17856.156;47801 B17856.128;47760 B17856.146;47808 B17856.129;47814 B17856.147;47847 B17856.130"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15716 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1478321) 67108864, degreeTerms% "15716 1;15721 -1;31249 -1;34638 -1;34645 -1;36762 -1;40279 -2;42828 -2;42836 -2;43493 -2;46336 -1;47105 -1;47113 -1;47231 -1;44519 -1;46141 -1;46150 -1;47296 -1;46973 -2;47554 -2;47563 -2;47711 -2;47742 -1;47802 -1;47809 -1;47848 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15721 B17856.131;31249 B17856.99;34638 B17856.100;34645 B17856.101;36762 B17856.102;40279 B17856.103;42828 B17856.164;42836 B17856.105;43493 B17856.106;40279 B17856.107;42828 B17856.169;42836 B17856.109;43493 B17856.110;46336 B17856.111;47105 B17856.112;47113 B17856.113;47231 B17856.114;44519 B17856.115;46141 B17856.116;46150 B17856.117;47296 B17856.118;46973 B17856.119;47554 B17856.166;47563 B17856.121;47711 B17856.122;46973 B17856.123;47554 B17856.170;47563 B17856.125;47711 B17856.126;47742 B17856.127;47802 B17856.128;47809 B17856.129;47848 B17856.130"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15716 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-322347) 16777216, degreeTerms% "15716 1;15720 -1;31253 -1;34638 -1;34652 -1;36762 -1;40287 -2;42828 -2;42844 -2;43493 -2;46339 -1;47105 -1;47119 -1;47231 -1;44531 -1;46141 -1;46167 -1;47296 -1;46991 -2;47554 -2;47571 -2;47711 -2;47745 -1;47802 -1;47815 -1;47848 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15720 B17856.131;31253 B17856.162;34638 B17856.100;34652 B17856.133;36762 B17856.102;40287 B17856.150;42828 B17856.164;42844 B17856.135;43493 B17856.106;40287 B17856.163;42828 B17856.169;42844 B17856.137;43493 B17856.110;46339 B17856.152;47105 B17856.112;47119 B17856.139;47231 B17856.114;44531 B17856.158;46141 B17856.116;46167 B17856.141;47296 B17856.118;46991 B17856.154;47554 B17856.166;47571 B17856.143;47711 B17856.122;46991 B17856.160;47554 B17856.170;47571 B17856.145;47711 B17856.126;47745 B17856.156;47802 B17856.128;47815 B17856.147;47848 B17856.130"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15716 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2148091) 67108864, degreeTerms% "15716 1;15719 -1;31279 -1;34645 -1;34652 -1;36762 -1;40334 -2;42836 -2;42844 -2;43493 -2;46353 -1;47113 -1;47119 -1;47231 -1;44556 -1;46150 -1;46167 -1;47296 -1;47038 -2;47563 -2;47571 -2;47711 -2;47761 -1;47809 -1;47815 -1;47848 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15719 B17856.131;31279 B17856.132;34645 B17856.101;34652 B17856.133;36762 B17856.102;40334 B17856.134;42836 B17856.105;42844 B17856.135;43493 B17856.106;40334 B17856.136;42836 B17856.109;42844 B17856.137;43493 B17856.110;46353 B17856.138;47113 B17856.113;47119 B17856.139;47231 B17856.114;44556 B17856.140;46150 B17856.117;46167 B17856.141;47296 B17856.118;47038 B17856.142;47563 B17856.121;47571 B17856.143;47711 B17856.122;47038 B17856.144;47563 B17856.125;47571 B17856.145;47711 B17856.126;47761 B17856.146;47809 B17856.129;47815 B17856.147;47848 B17856.130"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15716 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-878979) 33554432, degreeTerms% "15716 1;15718 -1;38001 -1;40279 -1;40287 -1;42828 -1;40334 -1;42836 -1;42844 -1;43493 -1;44594 -1;46336 -1;46339 -1;47105 -1;46353 -1;47113 -1;47119 -1;47231 -1;44704 -1;46973 -1;46991 -1;47554 -1;47038 -1;47563 -1;47571 -1;47711 -1;47188 -1;47742 -1;47745 -1;47802 -1;47761 -1;47809 -1;47815 -1;47848 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15718 B17856.148;38001 B17856.149;40279 B17856.103;40287 B17856.150;42828 B17856.164;40334 B17856.134;42836 B17856.105;42844 B17856.135;43493 B17856.106;44594 B17856.151;46336 B17856.111;46339 B17856.152;47105 B17856.112;46353 B17856.138;47113 B17856.113;47119 B17856.139;47231 B17856.114;44704 B17856.153;46973 B17856.119;46991 B17856.154;47554 B17856.166;47038 B17856.142;47563 B17856.121;47571 B17856.143;47711 B17856.122;47188 B17856.155;47742 B17856.127;47745 B17856.156;47802 B17856.128;47761 B17856.146;47809 B17856.129;47815 B17856.147;47848 B17856.130"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-878979) 33554432, degreeTerms% "15716 1;15718 -1;38001 -1;40279 -1;40287 -1;42828 -1;40334 -1;42836 -1;42844 -1;43493 -1;44594 -1;46336 -1;46339 -1;47105 -1;46353 -1;47113 -1;47119 -1;47231 -1;44704 -1;46973 -1;46991 -1;47554 -1;47038 -1;47563 -1;47571 -1;47711 -1;47188 -1;47742 -1;47745 -1;47802 -1;47761 -1;47809 -1;47815 -1;47848 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15716 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1472887) 67108864, degreeTerms% "15716 1;15717 -1;43683 -1;44519 -1;44531 -1;46141 -1;44556 -1;46150 -1;46167 -1;47296 -1;44704 -2;46973 -2;46991 -2;47554 -2;47038 -2;47563 -2;47571 -2;47711 -2;47188 -1;47742 -1;47745 -1;47802 -1;47761 -1;47809 -1;47815 -1;47848 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15717 B17856.131;43683 B17856.157;44519 B17856.115;44531 B17856.158;46141 B17856.116;44556 B17856.140;46150 B17856.117;46167 B17856.141;47296 B17856.118;44704 B17856.153;46973 B17856.119;46991 B17856.154;47554 B17856.166;47038 B17856.142;47563 B17856.121;47571 B17856.143;47711 B17856.122;44704 B17856.159;46973 B17856.123;46991 B17856.160;47554 B17856.170;47038 B17856.144;47563 B17856.125;47571 B17856.145;47711 B17856.126;47188 B17856.155;47742 B17856.127;47745 B17856.156;47802 B17856.128;47761 B17856.146;47809 B17856.129;47815 B17856.147;47848 B17856.130"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15722 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-190915) 8388608, degreeTerms% "15722 1;15727 -1;31254 -1;34640 -1;34648 -1;36763 -1;40282 -1;42829 -1;42838 -1;43494 -1;40288 -1;42830 -1;42839 -1;43495 -1;46340 -1;47106 -1;47115 -1;47232 -1;44536 -1;46147 -1;46165 -1;47297 -1;46988 -1;47556 -1;47566 -1;47712 -1;46996 -1;47558 -1;47569 -1;47713 -1;47746 -1;47803 -1;47812 -1;47850 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15727 B17856.98;31254 B17856.99;34640 B17856.100;34648 B17856.101;36763 B17856.102;40282 B17856.103;42829 B17856.104;42838 B17856.105;43494 B17856.106;40288 B17856.107;42830 B17856.108;42839 B17856.109;43495 B17856.110;46340 B17856.111;47106 B17856.112;47115 B17856.113;47232 B17856.114;44536 B17856.115;46147 B17856.116;46165 B17856.117;47297 B17856.165;46988 B17856.119;47556 B17856.120;47566 B17856.121;47712 B17856.122;46996 B17856.123;47558 B17856.124;47569 B17856.125;47713 B17856.167;47746 B17856.127;47803 B17856.128;47812 B17856.129;47850 B17856.130"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-190915) 8388608, degreeTerms% "15722 1;15727 -1;31254 -1;34640 -1;34648 -1;36763 -1;40282 -1;42829 -1;42838 -1;43494 -1;40288 -1;42830 -1;42839 -1;43495 -1;46340 -1;47106 -1;47115 -1;47232 -1;44536 -1;46147 -1;46165 -1;47297 -1;46988 -1;47556 -1;47566 -1;47712 -1;46996 -1;47558 -1;47569 -1;47713 -1;47746 -1;47803 -1;47812 -1;47850 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15722 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1536645) 67108864, degreeTerms% "15722 1;15726 -1;31261 -1;34648 -2;36763 -1;40273 -1;42838 -2;43494 -1;40296 -1;42839 -2;43495 -1;46342 -1;47115 -2;47232 -1;44543 -1;46165 -2;47297 -1;46970 -1;47566 -2;47712 -1;47004 -1;47569 -2;47713 -1;47750 -1;47812 -2;47850 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15726 B17856.131;31261 B17856.132;34648 B17856.101;34648 B17856.133;36763 B17856.102;40273 B17856.134;42838 B17856.105;42838 B17856.135;43494 B17856.106;40296 B17856.136;42839 B17856.109;42839 B17856.137;43495 B17856.110;46342 B17856.171;47115 B17856.113;47115 B17856.139;47232 B17856.114;44543 B17856.140;46165 B17856.117;46165 B17856.141;47297 B17856.165;46970 B17856.142;47566 B17856.121;47566 B17856.143;47712 B17856.122;47004 B17856.144;47569 B17856.125;47569 B17856.145;47713 B17856.167;47750 B17856.172;47812 B17856.129;47812 B17856.147;47850 B17856.130"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15722 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1395081) 67108864, degreeTerms% "15722 1;15725 -1;37986 -1;40282 -2;42829 -1;40273 -1;42838 -2;43494 -1;44586 -1;46340 -2;47106 -1;46342 -1;47115 -2;47232 -1;44688 -1;46988 -2;47556 -1;46970 -1;47566 -2;47712 -1;47179 -1;47746 -2;47803 -1;47750 -1;47812 -2;47850 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15725 B17856.131;37986 B17856.173;40282 B17856.103;40282 B17856.150;42829 B17856.104;40273 B17856.134;42838 B17856.105;42838 B17856.135;43494 B17856.106;44586 B17856.174;46340 B17856.111;46340 B17856.152;47106 B17856.112;46342 B17856.171;47115 B17856.113;47115 B17856.139;47232 B17856.114;44688 B17856.175;46988 B17856.119;46988 B17856.154;47556 B17856.120;46970 B17856.142;47566 B17856.121;47566 B17856.143;47712 B17856.122;47179 B17856.176;47746 B17856.127;47746 B17856.156;47803 B17856.128;47750 B17856.172;47812 B17856.129;47812 B17856.147;47850 B17856.130"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15722 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1308345) 67108864, degreeTerms% "15722 1;15724 -1;38002 -1;40288 -2;42830 -1;40296 -1;42839 -2;43495 -1;44586 -1;46340 -2;47106 -1;46342 -1;47115 -2;47232 -1;44714 -1;46996 -2;47558 -1;47004 -1;47569 -2;47713 -1;47179 -1;47746 -2;47803 -1;47750 -1;47812 -2;47850 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15724 B17856.131;38002 B17856.168;40288 B17856.107;40288 B17856.163;42830 B17856.108;40296 B17856.136;42839 B17856.109;42839 B17856.137;43495 B17856.110;44586 B17856.174;46340 B17856.111;46340 B17856.152;47106 B17856.112;46342 B17856.171;47115 B17856.113;47115 B17856.139;47232 B17856.114;44714 B17856.159;46996 B17856.123;46996 B17856.160;47558 B17856.124;47004 B17856.144;47569 B17856.125;47569 B17856.145;47713 B17856.167;47179 B17856.176;47746 B17856.127;47746 B17856.156;47803 B17856.128;47750 B17856.172;47812 B17856.129;47812 B17856.147;47850 B17856.130"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15722 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1665019) 67108864, degreeTerms% "15722 1;15723 -1;43695 -1;44536 -2;46147 -1;44543 -1;46165 -2;47297 -1;44688 -1;46988 -2;47556 -1;46970 -1;47566 -2;47712 -1;44714 -1;46996 -2;47558 -1;47004 -1;47569 -2;47713 -1;47179 -1;47746 -2;47803 -1;47750 -1;47812 -2;47850 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15723 B17856.131;43695 B17856.157;44536 B17856.115;44536 B17856.158;46147 B17856.116;44543 B17856.140;46165 B17856.117;46165 B17856.141;47297 B17856.165;44688 B17856.175;46988 B17856.119;46988 B17856.154;47556 B17856.120;46970 B17856.142;47566 B17856.121;47566 B17856.143;47712 B17856.122;44714 B17856.159;46996 B17856.123;46996 B17856.160;47558 B17856.124;47004 B17856.144;47569 B17856.125;47569 B17856.145;47713 B17856.167;47179 B17856.176;47746 B17856.127;47746 B17856.156;47803 B17856.128;47750 B17856.172;47812 B17856.129;47812 B17856.147;47850 B17856.130"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15728 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1927157) 67108864, degreeTerms% "15728 1;15732 -1;31255 -1;34641 -1;34649 -1;36764 -1;40289 -2;42831 -2;42841 -2;43496 -2;46341 -1;47107 -1;47117 -1;47233 -1;44532 -1;46145 -1;46154 -1;47297 -1;46992 -2;47557 -2;47568 -2;47713 -2;47747 -1;47804 -1;47813 -1;47851 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15732 B17856.98;31255 B17856.99;34641 B17856.100;34649 B17856.101;36764 B17856.102;40289 B17856.103;42831 B17856.104;42841 B17856.105;43496 B17856.106;40289 B17856.107;42831 B17856.108;42841 B17856.109;43496 B17856.110;46341 B17856.111;47107 B17856.112;47117 B17856.113;47233 B17856.114;44532 B17856.115;46145 B17856.116;46154 B17856.177;47297 B17856.118;46992 B17856.119;47557 B17856.120;47568 B17856.121;47713 B17856.122;46992 B17856.123;47557 B17856.124;47568 B17856.125;47713 B17856.126;47747 B17856.127;47804 B17856.128;47813 B17856.129;47851 B17856.130"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1927157) 67108864, degreeTerms% "15728 1;15732 -1;31255 -1;34641 -1;34649 -1;36764 -1;40289 -2;42831 -2;42841 -2;43496 -2;46341 -1;47107 -1;47117 -1;47233 -1;44532 -1;46145 -1;46154 -1;47297 -1;46992 -2;47557 -2;47568 -2;47713 -2;47747 -1;47804 -1;47813 -1;47851 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15728 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1466371) 33554432, degreeTerms% "15728 1;15731 -1;31268 -1;34649 -2;36764 -1;40304 -2;42841 -4;43496 -2;46349 -1;47117 -2;47233 -1;44524 -1;46154 -2;47297 -1;46981 -2;47568 -4;47713 -2;47758 -1;47813 -2;47851 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15731 B17856.131;31268 B17856.132;34649 B17856.101;34649 B17856.133;36764 B17856.102;40304 B17856.134;42841 B17856.105;42841 B17856.135;43496 B17856.106;40304 B17856.136;42841 B17856.109;42841 B17856.137;43496 B17856.110;46349 B17856.171;47117 B17856.113;47117 B17856.139;47233 B17856.114;44524 B17856.140;46154 B17856.177;46154 B17856.178;47297 B17856.118;46981 B17856.142;47568 B17856.121;47568 B17856.143;47713 B17856.122;46981 B17856.144;47568 B17856.125;47568 B17856.145;47713 B17856.126;47758 B17856.172;47813 B17856.129;47813 B17856.147;47851 B17856.130"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15728 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-223467) 8388608, degreeTerms% "15728 1;15730 -1;38003 -1;40289 -2;42831 -1;40304 -1;42841 -2;43496 -1;44595 -1;46341 -2;47107 -1;46349 -1;47117 -2;47233 -1;44706 -1;46992 -2;47557 -1;46981 -1;47568 -2;47713 -1;47189 -1;47747 -2;47804 -1;47758 -1;47813 -2;47851 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15730 B17856.148;38003 B17856.149;40289 B17856.103;40289 B17856.150;42831 B17856.104;40304 B17856.134;42841 B17856.105;42841 B17856.135;43496 B17856.106;44595 B17856.151;46341 B17856.111;46341 B17856.152;47107 B17856.112;46349 B17856.171;47117 B17856.113;47117 B17856.139;47233 B17856.114;44706 B17856.175;46992 B17856.119;46992 B17856.154;47557 B17856.120;46981 B17856.142;47568 B17856.121;47568 B17856.143;47713 B17856.122;47189 B17856.176;47747 B17856.127;47747 B17856.156;47804 B17856.128;47758 B17856.172;47813 B17856.129;47813 B17856.147;47851 B17856.130"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-223467) 8388608, degreeTerms% "15728 1;15730 -1;38003 -1;40289 -2;42831 -1;40304 -1;42841 -2;43496 -1;44595 -1;46341 -2;47107 -1;46349 -1;47117 -2;47233 -1;44706 -1;46992 -2;47557 -1;46981 -1;47568 -2;47713 -1;47189 -1;47747 -2;47804 -1;47758 -1;47813 -2;47851 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15728 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1781533) 67108864, degreeTerms% "15728 1;15729 -1;43685 -1;44532 -2;46145 -1;44524 -1;46154 -2;47297 -1;44706 -2;46992 -4;47557 -2;46981 -2;47568 -4;47713 -2;47189 -1;47747 -2;47804 -1;47758 -1;47813 -2;47851 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15729 B17856.131;43685 B17856.179;44532 B17856.115;44532 B17856.158;46145 B17856.116;44524 B17856.140;46154 B17856.177;46154 B17856.178;47297 B17856.118;44706 B17856.175;46992 B17856.119;46992 B17856.154;47557 B17856.120;46981 B17856.142;47568 B17856.121;47568 B17856.143;47713 B17856.122;44706 B17856.180;46992 B17856.123;46992 B17856.160;47557 B17856.124;46981 B17856.144;47568 B17856.125;47568 B17856.145;47713 B17856.126;47189 B17856.176;47747 B17856.127;47747 B17856.156;47804 B17856.128;47758 B17856.172;47813 B17856.129;47813 B17856.147;47851 B17856.130"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15733 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-661893) 33554432, degreeTerms% "15733 1;15737 -1;31256 -1;34642 -1;34653 -1;36765 -1;40283 -2;42830 -2;42845 -2;43497 -2;46342 -1;47108 -1;47120 -1;47234 -1;44537 -1;46148 -1;46170 -1;47298 -1;46989 -2;47558 -2;47574 -2;47715 -2;47750 -1;47805 -1;47818 -1;47852 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15737 B17856.98;31256 B17856.99;34642 B17856.100;34653 B17856.101;36765 B17856.102;40283 B17856.103;42830 B17856.164;42845 B17856.105;43497 B17856.106;40283 B17856.107;42830 B17856.169;42845 B17856.109;43497 B17856.110;46342 B17856.111;47108 B17856.112;47120 B17856.113;47234 B17856.114;44537 B17856.115;46148 B17856.116;46170 B17856.117;47298 B17856.165;46989 B17856.119;47558 B17856.166;47574 B17856.121;47715 B17856.122;46989 B17856.123;47558 B17856.170;47574 B17856.125;47715 B17856.126;47750 B17856.127;47805 B17856.128;47818 B17856.129;47852 B17856.130"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-661893) 33554432, degreeTerms% "15733 1;15737 -1;31256 -1;34642 -1;34653 -1;36765 -1;40283 -2;42830 -2;42845 -2;43497 -2;46342 -1;47108 -1;47120 -1;47234 -1;44537 -1;46148 -1;46170 -1;47298 -1;46989 -2;47558 -2;47574 -2;47715 -2;47750 -1;47805 -1;47818 -1;47852 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15733 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-562975) 67108864, degreeTerms% "15733 1;15736 -1;31280 -1;34653 -2;36765 -1;40325 -2;42845 -4;43497 -2;46354 -1;47120 -2;47234 -1;44566 -1;46170 -2;47298 -1;47028 -2;47574 -4;47715 -2;47764 -1;47818 -2;47852 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15736 B17856.131;31280 B17856.132;34653 B17856.101;34653 B17856.133;36765 B17856.102;40325 B17856.134;42845 B17856.105;42845 B17856.135;43497 B17856.106;40325 B17856.136;42845 B17856.109;42845 B17856.137;43497 B17856.110;46354 B17856.138;47120 B17856.113;47120 B17856.139;47234 B17856.114;44566 B17856.140;46170 B17856.117;46170 B17856.141;47298 B17856.165;47028 B17856.142;47574 B17856.121;47574 B17856.143;47715 B17856.122;47028 B17856.144;47574 B17856.125;47574 B17856.145;47715 B17856.126;47764 B17856.146;47818 B17856.129;47818 B17856.147;47852 B17856.130"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15733 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-149071) 16777216, degreeTerms% "15733 1;15735 -1;37991 -1;40283 -2;42830 -1;40325 -1;42845 -2;43497 -1;44576 -1;46342 -2;47108 -1;46354 -1;47120 -2;47234 -1;44694 -1;46989 -2;47558 -1;47028 -1;47574 -2;47715 -1;47168 -1;47750 -2;47805 -1;47764 -1;47818 -2;47852 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15735 B17856.148;37991 B17856.149;40283 B17856.103;40283 B17856.150;42830 B17856.164;40325 B17856.134;42845 B17856.105;42845 B17856.135;43497 B17856.106;44576 B17856.151;46342 B17856.111;46342 B17856.152;47108 B17856.112;46354 B17856.138;47120 B17856.113;47120 B17856.139;47234 B17856.114;44694 B17856.153;46989 B17856.119;46989 B17856.154;47558 B17856.166;47028 B17856.142;47574 B17856.121;47574 B17856.143;47715 B17856.122;47168 B17856.155;47750 B17856.127;47750 B17856.156;47805 B17856.128;47764 B17856.146;47818 B17856.129;47818 B17856.147;47852 B17856.130"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-149071) 16777216, degreeTerms% "15733 1;15735 -1;37991 -1;40283 -2;42830 -1;40325 -1;42845 -2;43497 -1;44576 -1;46342 -2;47108 -1;46354 -1;47120 -2;47234 -1;44694 -1;46989 -2;47558 -1;47028 -1;47574 -2;47715 -1;47168 -1;47750 -2;47805 -1;47764 -1;47818 -2;47852 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15733 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1269393) 67108864, degreeTerms% "15733 1;15734 -1;43696 -1;44537 -2;46148 -1;44566 -1;46170 -2;47298 -1;44694 -2;46989 -4;47558 -2;47028 -2;47574 -4;47715 -2;47168 -1;47750 -2;47805 -1;47764 -1;47818 -2;47852 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15734 B17856.131;43696 B17856.157;44537 B17856.115;44537 B17856.158;46148 B17856.116;44566 B17856.140;46170 B17856.117;46170 B17856.141;47298 B17856.165;44694 B17856.153;46989 B17856.119;46989 B17856.154;47558 B17856.166;47028 B17856.142;47574 B17856.121;47574 B17856.143;47715 B17856.122;44694 B17856.159;46989 B17856.123;46989 B17856.160;47558 B17856.170;47028 B17856.144;47574 B17856.125;47574 B17856.145;47715 B17856.126;47168 B17856.155;47750 B17856.127;47750 B17856.156;47805 B17856.128;47764 B17856.146;47818 B17856.129;47818 B17856.147;47852 B17856.130"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15738 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-5842721) 67108864, degreeTerms% "15738 1;15743 -1;31257 -1;34654 -2;36766 -1;40265 -1;42832 -2;43498 -1;40290 -1;42847 -2;43505 -1;46332 -1;47122 -2;47235 -1;44538 -1;46171 -2;47299 -1;46960 -1;47560 -2;47716 -1;46997 -1;47588 -2;47727 -1;47738 -1;47819 -2;47853 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15743 B17856.131;31257 B17856.99;34654 B17856.100;34654 B17856.101;36766 B17856.102;40265 B17856.103;42832 B17856.164;42832 B17856.181;43498 B17856.106;40290 B17856.107;42847 B17856.108;42847 B17856.109;43505 B17856.110;46332 B17856.182;47122 B17856.112;47122 B17856.113;47235 B17856.114;44538 B17856.115;46171 B17856.116;46171 B17856.117;47299 B17856.165;46960 B17856.119;47560 B17856.166;47560 B17856.183;47716 B17856.122;46997 B17856.123;47588 B17856.124;47588 B17856.125;47727 B17856.167;47738 B17856.184;47819 B17856.128;47819 B17856.129;47853 B17856.130"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15738 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-766989) 8388608, degreeTerms% "15738 1;15742 -1;31281 -1;34654 -1;34678 -1;36766 -1;40314 -1;42832 -1;42863 -1;43498 -1;40335 -1;42847 -1;42866 -1;43505 -1;46356 -1;47122 -1;47150 -1;47235 -1;44567 -1;46171 -1;46195 -1;47299 -1;47014 -1;47560 -1;47594 -1;47716 -1;47046 -1;47588 -1;47603 -1;47727 -1;47765 -1;47819 -1;47834 -1;47853 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15742 B17856.161;31281 B17856.162;34654 B17856.100;34678 B17856.133;36766 B17856.102;40314 B17856.150;42832 B17856.164;42863 B17856.135;43498 B17856.106;40335 B17856.163;42847 B17856.108;42866 B17856.137;43505 B17856.110;46356 B17856.152;47122 B17856.112;47150 B17856.139;47235 B17856.114;44567 B17856.158;46171 B17856.116;46195 B17856.141;47299 B17856.165;47014 B17856.154;47560 B17856.166;47594 B17856.143;47716 B17856.122;47046 B17856.160;47588 B17856.124;47603 B17856.145;47727 B17856.167;47765 B17856.156;47819 B17856.128;47834 B17856.147;47853 B17856.130"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-766989) 8388608, degreeTerms% "15738 1;15742 -1;31281 -1;34654 -1;34678 -1;36766 -1;40314 -1;42832 -1;42863 -1;43498 -1;40335 -1;42847 -1;42866 -1;43505 -1;46356 -1;47122 -1;47150 -1;47235 -1;44567 -1;46171 -1;46195 -1;47299 -1;47014 -1;47560 -1;47594 -1;47716 -1;47046 -1;47588 -1;47603 -1;47727 -1;47765 -1;47819 -1;47834 -1;47853 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8191, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15738 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-364371) 8388608, degreeTerms% "15738 1;15741 -1;37979 -1;40265 -1;40314 -2;42832 -2;42863 -1;43498 -1;44578 -1;46332 -1;46356 -2;47122 -2;47150 -1;47235 -1;44679 -1;46960 -1;47014 -2;47560 -2;47594 -1;47716 -1;47169 -1;47738 -1;47765 -2;47819 -2;47834 -1;47853 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15741 B17856.131;37979 B17856.149;40265 B17856.103;40314 B17856.150;42832 B17856.164;40314 B17856.134;42832 B17856.181;42863 B17856.135;43498 B17856.106;44578 B17856.151;46332 B17856.182;46356 B17856.152;47122 B17856.112;46356 B17856.138;47122 B17856.113;47150 B17856.139;47235 B17856.114;44679 B17856.153;46960 B17856.119;47014 B17856.154;47560 B17856.166;47014 B17856.142;47560 B17856.183;47594 B17856.143;47716 B17856.122;47169 B17856.155;47738 B17856.184;47765 B17856.156;47819 B17856.128;47765 B17856.146;47819 B17856.129;47834 B17856.147;47853 B17856.130"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08191.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17968
end
