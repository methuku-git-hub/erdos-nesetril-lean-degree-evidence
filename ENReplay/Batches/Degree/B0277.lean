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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17664
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P028
public import ENReplay.Keys.P051
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P065
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P072
public import ENReplay.Keys.P074
public import ENReplay.Keys.P076
public import ENReplay.Keys.P077
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159
public import ENReplay.Keys.P052
public import ENReplay.Keys.P062
public import ENReplay.Keys.P066
public import ENReplay.Keys.P075

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows17728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15491 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-300767) 16777216, degreeTerms% "15491 1;15495 -1;30682 -1;34443 -1;34488 -1;36710 -1;37680 -2;42425 -2;42609 -2;43418 -2;42442 -1;46880 -1;46923 -1;47181 -1;39944 -1;45739 -1;45891 -1;47255 -1;42621 -2;46927 -2;47386 -2;47631 -2;43424 -1;47186 -1;47643 -1;47772 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15495 B17664.58;30682 B17664.59;34443 B17664.60;34488 B17664.2;36710 B17664.4;37680 B17664.35;42425 B17664.37;42609 B17664.6;43418 B17664.8;37680 B17664.61;42425 B17664.62;42609 B17664.10;43418 B17664.12;42442 B17664.39;46880 B17664.41;46923 B17664.14;47181 B17664.16;39944 B17664.51;45739 B17664.53;45891 B17664.18;47255 B17664.20;42621 B17664.43;46927 B17664.45;47386 B17664.22;47631 B17664.24;42621 B17664.55;46927 B17664.57;47386 B17664.26;47631 B17664.28;43424 B17664.47;47186 B17664.49;47643 B17664.30;47772 B17664.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-300767) 16777216, degreeTerms% "15491 1;15495 -1;30682 -1;34443 -1;34488 -1;36710 -1;37680 -2;42425 -2;42609 -2;43418 -2;42442 -1;46880 -1;46923 -1;47181 -1;39944 -1;45739 -1;45891 -1;47255 -1;42621 -2;46927 -2;47386 -2;47631 -2;43424 -1;47186 -1;47643 -1;47772 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15491 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1155285) 67108864, degreeTerms% "15491 1;15494 -1;31182 -1;34488 -2;36710 -1;40003 -2;42609 -4;43418 -2;45771 -1;46923 -2;47181 -1;44320 -1;45891 -2;47255 -1;45933 -2;47386 -4;47631 -2;47265 -1;47643 -2;47772 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15494 B17664.0;31182 B17664.1;34488 B17664.2;34488 B17664.3;36710 B17664.4;40003 B17664.5;42609 B17664.6;42609 B17664.7;43418 B17664.8;40003 B17664.9;42609 B17664.10;42609 B17664.11;43418 B17664.12;45771 B17664.13;46923 B17664.14;46923 B17664.15;47181 B17664.16;44320 B17664.17;45891 B17664.18;45891 B17664.19;47255 B17664.20;45933 B17664.21;47386 B17664.22;47386 B17664.23;47631 B17664.24;45933 B17664.25;47386 B17664.26;47386 B17664.27;47631 B17664.28;47265 B17664.29;47643 B17664.30;47643 B17664.69;47772 B17664.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15491 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1034375) 67108864, degreeTerms% "15491 1;15493 -1;30704 -1;37680 -2;42425 -1;40003 -1;42609 -2;43418 -1;34454 -1;42442 -2;46880 -1;45771 -1;46923 -2;47181 -1;34498 -1;42621 -2;46927 -1;45933 -1;47386 -2;47631 -1;36717 -1;43424 -2;47186 -1;47265 -1;47643 -2;47772 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15493 B17664.72;30704 B17664.34;37680 B17664.35;37680 B17664.36;42425 B17664.37;40003 B17664.5;42609 B17664.6;42609 B17664.7;43418 B17664.8;34454 B17664.38;42442 B17664.39;42442 B17664.40;46880 B17664.41;45771 B17664.13;46923 B17664.14;46923 B17664.15;47181 B17664.16;34498 B17664.42;42621 B17664.43;42621 B17664.44;46927 B17664.45;45933 B17664.21;47386 B17664.22;47386 B17664.23;47631 B17664.24;36717 B17664.46;43424 B17664.47;43424 B17664.48;47186 B17664.49;47265 B17664.29;47643 B17664.30;47643 B17664.69;47772 B17664.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1034375) 67108864, degreeTerms% "15491 1;15493 -1;30704 -1;37680 -2;42425 -1;40003 -1;42609 -2;43418 -1;34454 -1;42442 -2;46880 -1;45771 -1;46923 -2;47181 -1;34498 -1;42621 -2;46927 -1;45933 -1;47386 -2;47631 -1;36717 -1;43424 -2;47186 -1;47265 -1;47643 -2;47772 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15491 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-469765) 33554432, degreeTerms% "15491 1;15492 -1;31151 -1;39944 -2;45739 -1;44320 -1;45891 -2;47255 -1;34498 -2;42621 -4;46927 -2;45933 -2;47386 -4;47631 -2;36717 -1;43424 -2;47186 -1;47265 -1;47643 -2;47772 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15492 B17664.0;31151 B17664.50;39944 B17664.51;39944 B17664.52;45739 B17664.53;44320 B17664.17;45891 B17664.18;45891 B17664.19;47255 B17664.20;34498 B17664.42;42621 B17664.43;42621 B17664.44;46927 B17664.45;45933 B17664.21;47386 B17664.22;47386 B17664.23;47631 B17664.24;34498 B17664.54;42621 B17664.55;42621 B17664.56;46927 B17664.57;45933 B17664.25;47386 B17664.26;47386 B17664.27;47631 B17664.28;36717 B17664.46;43424 B17664.47;43424 B17664.48;47186 B17664.49;47265 B17664.29;47643 B17664.30;47643 B17664.69;47772 B17664.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15496 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-566613) 67108864, degreeTerms% "15496 1;15499 -1;30683 -1;34445 -1;34484 -1;36712 -1;37677 -1;42427 -2;42601 -2;43419 -2;37681 -1;42430 -1;42602 -1;43420 -1;46881 -1;46919 -2;47182 -2;39952 -1;45744 -1;45889 -1;47259 -1;47379 -1;47633 -2;42628 -1;46932 -1;47384 -1;47636 -1;47773 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15499 B17664.74;30683 B17664.59;34445 B17664.60;34484 B17664.2;36712 B17664.4;37677 B17664.35;42427 B17664.37;42601 B17664.6;43419 B17664.8;37681 B17664.61;42430 B17664.62;42602 B17664.10;43420 B17664.12;42427 B17664.39;46881 B17664.41;46919 B17664.14;47182 B17664.16;39952 B17664.51;45744 B17664.53;45889 B17664.18;47259 B17664.20;42601 B17664.43;46919 B17664.45;47379 B17664.22;47633 B17664.24;42628 B17664.55;46932 B17664.57;47384 B17664.26;47636 B17664.28;43419 B17664.47;47182 B17664.49;47633 B17664.30;47773 B17664.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15496 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-769849) 67108864, degreeTerms% "15496 1;15498 -1;30700 -1;34445 -1;34503 -1;36712 -1;37681 -1;42427 -1;42628 -1;43419 -1;37693 -1;42430 -2;42636 -2;43420 -2;46881 -1;46932 -2;47182 -2;39961 -1;45744 -1;45935 -1;47259 -1;42602 -1;46919 -1;47384 -1;47633 -1;47425 -1;47636 -2;47773 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15498 B17664.74;30700 B17664.75;34445 B17664.60;34503 B17664.3;36712 B17664.4;37681 B17664.76;42427 B17664.37;42628 B17664.7;43419 B17664.8;37693 B17664.71;42430 B17664.62;42636 B17664.11;43420 B17664.12;42430 B17664.40;46881 B17664.41;46932 B17664.15;47182 B17664.16;39961 B17664.52;45744 B17664.53;45935 B17664.19;47259 B17664.20;42602 B17664.44;46919 B17664.45;47384 B17664.67;47633 B17664.24;42636 B17664.56;46932 B17664.57;47425 B17664.27;47636 B17664.28;43420 B17664.48;47182 B17664.49;47636 B17664.69;47773 B17664.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15496 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-757407) 67108864, degreeTerms% "15496 1;15497 -1;31157 -1;34484 -1;34503 -1;36712 -1;39952 -1;42601 -1;42628 -1;43419 -1;39961 -1;42602 -1;42636 -1;43420 -1;45744 -1;46919 -1;46932 -1;47182 -1;44322 -1;45889 -2;45935 -2;47259 -2;47379 -1;47384 -2;47633 -2;47425 -1;47636 -2;47773 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15497 B17664.74;31157 B17664.1;34484 B17664.2;34503 B17664.3;36712 B17664.4;39952 B17664.5;42601 B17664.6;42628 B17664.7;43419 B17664.8;39961 B17664.9;42602 B17664.10;42636 B17664.11;43420 B17664.12;45744 B17664.13;46919 B17664.14;46932 B17664.15;47182 B17664.16;44322 B17664.66;45889 B17664.18;45935 B17664.19;47259 B17664.20;45889 B17664.21;47379 B17664.22;47384 B17664.67;47633 B17664.24;45935 B17664.25;47384 B17664.26;47425 B17664.27;47636 B17664.28;47259 B17664.68;47633 B17664.30;47636 B17664.69;47773 B17664.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15496 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-566613) 67108864, degreeTerms% "15496 1;15499 -1;30683 -1;37677 -1;37681 -1;42427 -2;39952 -1;42601 -2;42628 -1;43419 -2;34445 -1;42430 -1;46881 -1;45744 -1;46919 -2;46932 -1;47182 -2;34484 -1;42602 -1;45889 -1;47379 -1;47384 -1;47633 -2;36712 -1;43420 -1;47259 -1;47636 -1;47773 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15499 B17664.74;30683 B17664.59;34445 B17664.60;34484 B17664.2;36712 B17664.4;37677 B17664.35;42427 B17664.37;42601 B17664.6;43419 B17664.8;37681 B17664.61;42430 B17664.62;42602 B17664.10;43420 B17664.12;42427 B17664.39;46881 B17664.41;46919 B17664.14;47182 B17664.16;39952 B17664.51;45744 B17664.53;45889 B17664.18;47259 B17664.20;42601 B17664.43;46919 B17664.45;47379 B17664.22;47633 B17664.24;42628 B17664.55;46932 B17664.57;47384 B17664.26;47636 B17664.28;43419 B17664.47;47182 B17664.49;47633 B17664.30;47773 B17664.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15496 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-769849) 67108864, degreeTerms% "15496 1;15498 -1;30700 -1;37681 -1;37693 -1;42430 -2;39961 -1;42602 -1;42636 -2;43420 -2;34445 -1;42427 -1;46881 -1;45744 -1;46919 -1;46932 -2;47182 -2;34503 -1;42628 -1;45935 -1;47384 -1;47425 -1;47636 -2;36712 -1;43419 -1;47259 -1;47633 -1;47773 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15498 B17664.74;30700 B17664.75;34445 B17664.60;34503 B17664.3;36712 B17664.4;37681 B17664.76;42427 B17664.37;42628 B17664.7;43419 B17664.8;37693 B17664.71;42430 B17664.62;42636 B17664.11;43420 B17664.12;42430 B17664.40;46881 B17664.41;46932 B17664.15;47182 B17664.16;39961 B17664.52;45744 B17664.53;45935 B17664.19;47259 B17664.20;42602 B17664.44;46919 B17664.45;47384 B17664.67;47633 B17664.24;42636 B17664.56;46932 B17664.57;47425 B17664.27;47636 B17664.28;43420 B17664.48;47182 B17664.49;47636 B17664.69;47773 B17664.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15496 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-757407) 67108864, degreeTerms% "15496 1;15497 -1;31157 -1;39952 -1;39961 -1;45744 -1;44322 -1;45889 -2;45935 -2;47259 -2;34484 -1;42601 -1;42602 -1;46919 -1;47379 -1;47384 -2;47633 -2;34503 -1;42628 -1;42636 -1;46932 -1;47425 -1;47636 -2;36712 -1;43419 -1;43420 -1;47182 -1;47773 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15497 B17664.74;31157 B17664.1;34484 B17664.2;34503 B17664.3;36712 B17664.4;39952 B17664.5;42601 B17664.6;42628 B17664.7;43419 B17664.8;39961 B17664.9;42602 B17664.10;42636 B17664.11;43420 B17664.12;45744 B17664.13;46919 B17664.14;46932 B17664.15;47182 B17664.16;44322 B17664.66;45889 B17664.18;45935 B17664.19;47259 B17664.20;45889 B17664.21;47379 B17664.22;47384 B17664.67;47633 B17664.24;45935 B17664.25;47384 B17664.26;47425 B17664.27;47636 B17664.28;47259 B17664.68;47633 B17664.30;47636 B17664.69;47773 B17664.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15500 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-265541) 67108864, degreeTerms% "15500 1;15505 -1;30684 -1;34446 -1;34485 -1;36713 -1;37682 -2;42431 -2;42603 -2;43421 -2;42443 -1;46882 -1;46921 -1;47183 -1;39945 -1;45742 -1;45888 -1;47258 -1;42622 -2;46929 -2;47383 -2;47635 -2;43425 -1;47187 -1;47642 -1;47774 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15505 B17664.0;30684 B17664.59;34446 B17664.60;34485 B17664.2;36713 B17664.4;37682 B17664.35;42431 B17664.37;42603 B17664.6;43421 B17664.8;37682 B17664.61;42431 B17664.62;42603 B17664.10;43421 B17664.12;42443 B17664.39;46882 B17664.41;46921 B17664.14;47183 B17664.16;39945 B17664.51;45742 B17664.53;45888 B17664.18;47258 B17664.20;42622 B17664.43;46929 B17664.45;47383 B17664.22;47635 B17664.24;42622 B17664.55;46929 B17664.57;47383 B17664.26;47635 B17664.28;43425 B17664.47;47187 B17664.49;47642 B17664.30;47774 B17664.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15500 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-549839) 67108864, degreeTerms% "15500 1;15504 -1;30701 -1;34446 -1;34508 -1;36713 -1;37694 -2;42431 -2;42643 -2;43421 -2;42452 -1;46882 -1;46944 -1;47183 -1;39954 -1;45742 -1;45928 -1;47258 -1;42630 -2;46929 -2;47420 -2;47635 -2;43429 -1;47187 -1;47648 -1;47774 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15504 B17664.0;30701 B17664.75;34446 B17664.60;34508 B17664.3;36713 B17664.4;37694 B17664.36;42431 B17664.37;42643 B17664.7;43421 B17664.8;37694 B17664.71;42431 B17664.62;42643 B17664.11;43421 B17664.12;42452 B17664.40;46882 B17664.41;46944 B17664.15;47183 B17664.16;39954 B17664.52;45742 B17664.53;45928 B17664.19;47258 B17664.20;42630 B17664.44;46929 B17664.45;47420 B17664.67;47635 B17664.24;42630 B17664.56;46929 B17664.57;47420 B17664.78;47635 B17664.28;43429 B17664.48;47187 B17664.49;47648 B17664.69;47774 B17664.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15500 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-461433) 67108864, degreeTerms% "15500 1;15503 -1;31163 -1;34485 -1;34508 -1;36713 -1;39969 -2;42603 -2;42643 -2;43421 -2;45765 -1;46921 -1;46944 -1;47183 -1;44315 -1;45888 -1;45928 -1;47258 -1;45926 -2;47383 -2;47420 -2;47635 -2;47264 -1;47642 -1;47648 -1;47774 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15503 B17664.0;31163 B17664.1;34485 B17664.2;34508 B17664.3;36713 B17664.4;39969 B17664.5;42603 B17664.6;42643 B17664.7;43421 B17664.8;39969 B17664.9;42603 B17664.10;42643 B17664.11;43421 B17664.12;45765 B17664.13;46921 B17664.14;46944 B17664.15;47183 B17664.16;44315 B17664.17;45888 B17664.18;45928 B17664.19;47258 B17664.20;45926 B17664.21;47383 B17664.22;47420 B17664.67;47635 B17664.24;45926 B17664.25;47383 B17664.26;47420 B17664.78;47635 B17664.28;47264 B17664.68;47642 B17664.30;47648 B17664.69;47774 B17664.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15500 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-381843) 67108864, degreeTerms% "15500 1;15502 -1;30705 -1;37682 -1;37694 -1;42431 -1;39969 -1;42603 -1;42643 -1;43421 -1;34455 -1;42443 -1;42452 -1;46882 -1;45765 -1;46921 -1;46944 -1;47183 -1;34499 -1;42622 -1;42630 -1;46929 -1;45926 -1;47383 -1;47420 -1;47635 -1;36718 -1;43425 -1;43429 -1;47187 -1;47264 -1;47642 -1;47648 -1;47774 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15502 B17664.33;30705 B17664.34;37682 B17664.35;37694 B17664.36;42431 B17664.37;39969 B17664.5;42603 B17664.6;42643 B17664.7;43421 B17664.8;34455 B17664.38;42443 B17664.39;42452 B17664.40;46882 B17664.41;45765 B17664.13;46921 B17664.14;46944 B17664.15;47183 B17664.16;34499 B17664.42;42622 B17664.43;42630 B17664.44;46929 B17664.45;45926 B17664.21;47383 B17664.22;47420 B17664.67;47635 B17664.24;36718 B17664.46;43425 B17664.47;43429 B17664.48;47187 B17664.49;47264 B17664.68;47642 B17664.30;47648 B17664.69;47774 B17664.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17744

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15500 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-381843) 67108864, degreeTerms% "15500 1;15502 -1;30705 -1;37682 -1;37694 -1;42431 -1;39969 -1;42603 -1;42643 -1;43421 -1;34455 -1;42443 -1;42452 -1;46882 -1;45765 -1;46921 -1;46944 -1;47183 -1;34499 -1;42622 -1;42630 -1;46929 -1;45926 -1;47383 -1;47420 -1;47635 -1;36718 -1;43425 -1;43429 -1;47187 -1;47264 -1;47642 -1;47648 -1;47774 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15502 B17664.33;30705 B17664.34;37682 B17664.35;37694 B17664.36;42431 B17664.37;39969 B17664.5;42603 B17664.6;42643 B17664.7;43421 B17664.8;34455 B17664.38;42443 B17664.39;42452 B17664.40;46882 B17664.41;45765 B17664.13;46921 B17664.14;46944 B17664.15;47183 B17664.16;34499 B17664.42;42622 B17664.43;42630 B17664.44;46929 B17664.45;45926 B17664.21;47383 B17664.22;47420 B17664.67;47635 B17664.24;36718 B17664.46;43425 B17664.47;43429 B17664.48;47187 B17664.49;47264 B17664.68;47642 B17664.30;47648 B17664.69;47774 B17664.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15500 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-396945) 33554432, degreeTerms% "15500 1;15501 -1;31152 -1;39945 -1;39954 -1;45742 -1;44315 -1;45888 -1;45928 -1;47258 -1;34499 -2;42622 -2;42630 -2;46929 -2;45926 -2;47383 -2;47420 -2;47635 -2;36718 -1;43425 -1;43429 -1;47187 -1;47264 -1;47642 -1;47648 -1;47774 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15501 B17664.0;31152 B17664.50;39945 B17664.51;39954 B17664.52;45742 B17664.53;44315 B17664.17;45888 B17664.18;45928 B17664.19;47258 B17664.20;34499 B17664.42;42622 B17664.43;42630 B17664.44;46929 B17664.45;45926 B17664.21;47383 B17664.22;47420 B17664.67;47635 B17664.24;34499 B17664.54;42622 B17664.55;42630 B17664.56;46929 B17664.57;45926 B17664.25;47383 B17664.26;47420 B17664.78;47635 B17664.28;36718 B17664.46;43425 B17664.47;43429 B17664.48;47187 B17664.49;47264 B17664.68;47642 B17664.30;47648 B17664.69;47774 B17664.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15506 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-199103) 16777216, degreeTerms% "15506 1;15508 -1;30707 -1;34457 -1;34505 -1;36720 -1;37695 -2;42453 -3;42637 -4;43432 -3;46883 -1;46942 -3;47190 -2;39962 -1;45763 -1;45925 -1;47263 -1;47419 -2;47647 -3;47775 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15508 B17664.73;30707 B17664.59;34457 B17664.60;34505 B17664.2;36720 B17664.4;37695 B17664.35;42453 B17664.37;42637 B17664.6;43432 B17664.8;37695 B17664.61;42453 B17664.62;42637 B17664.10;43432 B17664.12;42453 B17664.39;46883 B17664.41;46942 B17664.14;47190 B17664.16;39962 B17664.51;45763 B17664.53;45925 B17664.18;47263 B17664.20;42637 B17664.43;46942 B17664.45;47419 B17664.22;47647 B17664.24;42637 B17664.55;46942 B17664.57;47419 B17664.26;47647 B17664.28;43432 B17664.47;47190 B17664.49;47647 B17664.30;47775 B17664.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-199103) 16777216, degreeTerms% "15506 1;15508 -1;30707 -1;34457 -1;34505 -1;36720 -1;37695 -2;42453 -3;42637 -4;43432 -3;46883 -1;46942 -3;47190 -2;39962 -1;45763 -1;45925 -1;47263 -1;47419 -2;47647 -3;47775 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15506 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1152815) 33554432, degreeTerms% "15506 1;15507 -1;31159 -1;34505 -2;36720 -1;39962 -2;42637 -4;43432 -2;45763 -1;46942 -2;47190 -1;44314 -1;45925 -4;47263 -2;47419 -4;47647 -4;47775 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15507 B17664.74;31159 B17664.1;34505 B17664.2;34505 B17664.3;36720 B17664.4;39962 B17664.5;42637 B17664.6;42637 B17664.7;43432 B17664.8;39962 B17664.9;42637 B17664.10;42637 B17664.11;43432 B17664.12;45763 B17664.13;46942 B17664.14;46942 B17664.15;47190 B17664.16;44314 B17664.66;45925 B17664.18;45925 B17664.19;47263 B17664.20;45925 B17664.21;47419 B17664.22;47419 B17664.23;47647 B17664.24;45925 B17664.25;47419 B17664.26;47419 B17664.27;47647 B17664.28;47263 B17664.68;47647 B17664.30;47647 B17664.69;47775 B17664.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15506 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-199103) 16777216, degreeTerms% "15506 1;15508 -1;30707 -1;37695 -2;42453 -3;39962 -1;42637 -4;43432 -3;34457 -1;46883 -1;45763 -1;46942 -3;47190 -2;34505 -1;45925 -1;47419 -2;47647 -3;36720 -1;47263 -1;47775 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15508 B17664.73;30707 B17664.59;34457 B17664.60;34505 B17664.2;36720 B17664.4;37695 B17664.35;42453 B17664.37;42637 B17664.6;43432 B17664.8;37695 B17664.61;42453 B17664.62;42637 B17664.10;43432 B17664.12;42453 B17664.39;46883 B17664.41;46942 B17664.14;47190 B17664.16;39962 B17664.51;45763 B17664.53;45925 B17664.18;47263 B17664.20;42637 B17664.43;46942 B17664.45;47419 B17664.22;47647 B17664.24;42637 B17664.55;46942 B17664.57;47419 B17664.26;47647 B17664.28;43432 B17664.47;47190 B17664.49;47647 B17664.30;47775 B17664.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-199103) 16777216, degreeTerms% "15506 1;15508 -1;30707 -1;37695 -2;42453 -3;39962 -1;42637 -4;43432 -3;34457 -1;46883 -1;45763 -1;46942 -3;47190 -2;34505 -1;45925 -1;47419 -2;47647 -3;36720 -1;47263 -1;47775 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15506 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1152815) 33554432, degreeTerms% "15506 1;15507 -1;31159 -1;39962 -2;45763 -1;44314 -1;45925 -4;47263 -2;34505 -2;42637 -4;46942 -2;47419 -4;47647 -4;36720 -1;43432 -2;47190 -1;47775 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15507 B17664.74;31159 B17664.1;34505 B17664.2;34505 B17664.3;36720 B17664.4;39962 B17664.5;42637 B17664.6;42637 B17664.7;43432 B17664.8;39962 B17664.9;42637 B17664.10;42637 B17664.11;43432 B17664.12;45763 B17664.13;46942 B17664.14;46942 B17664.15;47190 B17664.16;44314 B17664.66;45925 B17664.18;45925 B17664.19;47263 B17664.20;45925 B17664.21;47419 B17664.22;47419 B17664.23;47647 B17664.24;45925 B17664.25;47419 B17664.26;47419 B17664.27;47647 B17664.28;47263 B17664.68;47647 B17664.30;47647 B17664.69;47775 B17664.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15509 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1071093) 33554432, degreeTerms% "15509 1;15514 -1;30710 -1;34521 -1;34532 -1;36724 -1;37761 -2;42665 -2;42694 -2;43436 -2;43036 -1;46960 -1;46972 -1;47194 -1;40521 -1;45956 -1;45979 -1;47270 -1;43223 -2;47432 -2;47448 -2;47656 -2;43584 -1;47738 -1;47751 -1;47806 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15514 B17664.94;30710 B17664.95;34521 B17664.96;34532 B17664.97;36724 B17664.98;37761 B17664.99;42665 B17664.100;42694 B17664.101;43436 B17664.102;37761 B17664.103;42665 B17664.104;42694 B17664.105;43436 B17664.106;43036 B17664.107;46960 B17664.108;46972 B17664.109;47194 B17664.110;40521 B17664.111;45956 B17664.112;45979 B17664.113;47270 B17664.114;43223 B17664.115;47432 B17664.116;47448 B17664.117;47656 B17664.118;43223 B17664.119;47432 B17664.120;47448 B17664.121;47656 B17664.122;43584 B17664.123;47738 B17664.124;47751 B17664.125;47806 B17664.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15509 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1665875) 67108864, degreeTerms% "15509 1;15513 -1;31185 -1;34521 -1;34593 -1;36724 -1;40109 -2;42665 -2;42785 -2;43436 -2;46271 -1;46960 -1;47048 -1;47194 -1;44411 -1;45956 -1;46102 -1;47270 -1;46735 -2;47432 -2;47505 -2;47656 -2;47652 -1;47738 -1;47776 -1;47806 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15513 B17664.94;31185 B17664.127;34521 B17664.96;34593 B17664.128;36724 B17664.98;40109 B17664.129;42665 B17664.100;42785 B17664.130;43436 B17664.102;40109 B17664.131;42665 B17664.104;42785 B17664.132;43436 B17664.106;46271 B17664.133;46960 B17664.108;47048 B17664.134;47194 B17664.110;44411 B17664.135;45956 B17664.112;46102 B17664.136;47270 B17664.114;46735 B17664.137;47432 B17664.116;47505 B17664.138;47656 B17664.118;46735 B17664.139;47432 B17664.120;47505 B17664.140;47656 B17664.122;47652 B17664.141;47738 B17664.124;47776 B17664.142;47806 B17664.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15509 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-488803) 16777216, degreeTerms% "15509 1;15512 -1;31222 -1;34532 -1;34593 -1;36724 -1;40185 -2;42694 -2;42785 -2;43436 -2;46326 -1;46972 -1;47048 -1;47194 -1;44459 -1;45979 -1;46102 -1;47270 -1;46774 -2;47448 -2;47505 -2;47656 -2;47654 -1;47751 -1;47776 -1;47806 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15512 B17664.94;31222 B17664.143;34532 B17664.97;34593 B17664.128;36724 B17664.98;40185 B17664.144;42694 B17664.101;42785 B17664.130;43436 B17664.102;40185 B17664.145;42694 B17664.105;42785 B17664.132;43436 B17664.106;46326 B17664.146;46972 B17664.109;47048 B17664.134;47194 B17664.110;44459 B17664.147;45979 B17664.113;46102 B17664.136;47270 B17664.114;46774 B17664.148;47448 B17664.117;47505 B17664.138;47656 B17664.118;46774 B17664.149;47448 B17664.121;47505 B17664.140;47656 B17664.122;47654 B17664.150;47751 B17664.125;47776 B17664.142;47806 B17664.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15509 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1418449) 67108864, degreeTerms% "15509 1;15511 -1;36943 -1;37761 -1;40109 -1;42665 -1;40185 -1;42694 -1;42785 -1;43436 -1;40619 -1;43036 -1;46271 -1;46960 -1;46326 -1;46972 -1;47048 -1;47194 -1;40752 -1;43223 -1;46735 -1;47432 -1;46774 -1;47448 -1;47505 -1;47656 -1;43434 -1;43584 -1;47652 -1;47738 -1;47654 -1;47751 -1;47776 -1;47806 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15511 B17664.151;36943 B17664.152;37761 B17664.99;40109 B17664.129;42665 B17664.100;40185 B17664.144;42694 B17664.101;42785 B17664.130;43436 B17664.102;40619 B17664.153;43036 B17664.107;46271 B17664.133;46960 B17664.108;46326 B17664.146;46972 B17664.109;47048 B17664.134;47194 B17664.110;40752 B17664.154;43223 B17664.115;46735 B17664.137;47432 B17664.116;46774 B17664.148;47448 B17664.117;47505 B17664.138;47656 B17664.118;43434 B17664.155;43584 B17664.123;47652 B17664.141;47738 B17664.124;47654 B17664.150;47751 B17664.125;47776 B17664.142;47806 B17664.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1418449) 67108864, degreeTerms% "15509 1;15511 -1;36943 -1;37761 -1;40109 -1;42665 -1;40185 -1;42694 -1;42785 -1;43436 -1;40619 -1;43036 -1;46271 -1;46960 -1;46326 -1;46972 -1;47048 -1;47194 -1;40752 -1;43223 -1;46735 -1;47432 -1;46774 -1;47448 -1;47505 -1;47656 -1;43434 -1;43584 -1;47652 -1;47738 -1;47654 -1;47751 -1;47776 -1;47806 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15509 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-811423) 33554432, degreeTerms% "15509 1;15510 -1;38054 -1;40521 -1;44411 -1;45956 -1;44459 -1;45979 -1;46102 -1;47270 -1;40752 -2;43223 -2;46735 -2;47432 -2;46774 -2;47448 -2;47505 -2;47656 -2;43434 -1;43584 -1;47652 -1;47738 -1;47654 -1;47751 -1;47776 -1;47806 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15510 B17664.94;38054 B17664.156;40521 B17664.111;44411 B17664.135;45956 B17664.112;44459 B17664.147;45979 B17664.113;46102 B17664.136;47270 B17664.114;40752 B17664.154;43223 B17664.115;46735 B17664.137;47432 B17664.116;46774 B17664.148;47448 B17664.117;47505 B17664.138;47656 B17664.118;40752 B17664.157;43223 B17664.119;46735 B17664.139;47432 B17664.120;46774 B17664.149;47448 B17664.121;47505 B17664.140;47656 B17664.122;43434 B17664.155;43584 B17664.123;47652 B17664.141;47738 B17664.124;47654 B17664.150;47751 B17664.125;47776 B17664.142;47806 B17664.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15515 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (120851) 67108864, degreeTerms% "15515 1;15519 -1;30711 -1;34522 -2;36725 -1;37762 -2;42667 -4;43437 -2;43037 -1;46961 -2;47195 -1;40522 -1;45958 -2;47271 -1;43224 -2;47434 -4;47657 -2;43585 -1;47740 -2;47807 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15519 B17664.94;30711 B17664.95;34522 B17664.96;34522 B17664.97;36725 B17664.98;37762 B17664.99;42667 B17664.100;42667 B17664.101;43437 B17664.102;37762 B17664.103;42667 B17664.104;42667 B17664.105;43437 B17664.106;43037 B17664.107;46961 B17664.108;46961 B17664.109;47195 B17664.110;40522 B17664.111;45958 B17664.112;45958 B17664.113;47271 B17664.114;43224 B17664.115;47434 B17664.116;47434 B17664.117;47657 B17664.118;43224 B17664.119;47434 B17664.120;47434 B17664.121;47657 B17664.122;43585 B17664.123;47740 B17664.124;47740 B17664.125;47807 B17664.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15515 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (143319) 67108864, degreeTerms% "15515 1;15518 -1;31189 -1;34522 -1;34597 -1;36725 -1;40117 -2;42667 -2;42790 -2;43437 -2;46278 -1;46961 -1;47052 -1;47195 -1;44417 -1;45958 -1;46105 -1;47271 -1;46741 -2;47434 -2;47510 -2;47657 -2;47653 -1;47740 -1;47777 -1;47807 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15518 B17664.158;31189 B17664.127;34522 B17664.96;34597 B17664.128;36725 B17664.98;40117 B17664.129;42667 B17664.100;42790 B17664.130;43437 B17664.102;40117 B17664.131;42667 B17664.104;42790 B17664.132;43437 B17664.106;46278 B17664.133;46961 B17664.108;47052 B17664.134;47195 B17664.110;44417 B17664.135;45958 B17664.112;46105 B17664.136;47271 B17664.114;46741 B17664.137;47434 B17664.116;47510 B17664.138;47657 B17664.118;46741 B17664.139;47434 B17664.120;47510 B17664.140;47657 B17664.122;47653 B17664.141;47740 B17664.124;47777 B17664.159;47807 B17664.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17760

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15515 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (143319) 67108864, degreeTerms% "15515 1;15518 -1;31189 -1;34522 -1;34597 -1;36725 -1;40117 -2;42667 -2;42790 -2;43437 -2;46278 -1;46961 -1;47052 -1;47195 -1;44417 -1;45958 -1;46105 -1;47271 -1;46741 -2;47434 -2;47510 -2;47657 -2;47653 -1;47740 -1;47777 -1;47807 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15518 B17664.158;31189 B17664.127;34522 B17664.96;34597 B17664.128;36725 B17664.98;40117 B17664.129;42667 B17664.100;42790 B17664.130;43437 B17664.102;40117 B17664.131;42667 B17664.104;42790 B17664.132;43437 B17664.106;46278 B17664.133;46961 B17664.108;47052 B17664.134;47195 B17664.110;44417 B17664.135;45958 B17664.112;46105 B17664.136;47271 B17664.114;46741 B17664.137;47434 B17664.116;47510 B17664.138;47657 B17664.118;46741 B17664.139;47434 B17664.120;47510 B17664.140;47657 B17664.122;47653 B17664.141;47740 B17664.124;47777 B17664.159;47807 B17664.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15515 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (34939) 33554432, degreeTerms% "15515 1;15517 -1;36944 -1;37762 -1;40117 -2;42667 -2;42790 -1;43437 -1;40620 -1;43037 -1;46278 -2;46961 -2;47052 -1;47195 -1;40753 -1;43224 -1;46741 -2;47434 -2;47510 -1;47657 -1;43435 -1;43585 -1;47653 -2;47740 -2;47777 -1;47807 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15517 B17664.151;36944 B17664.152;37762 B17664.99;40117 B17664.129;42667 B17664.100;40117 B17664.144;42667 B17664.101;42790 B17664.130;43437 B17664.102;40620 B17664.153;43037 B17664.107;46278 B17664.133;46961 B17664.108;46278 B17664.146;46961 B17664.109;47052 B17664.134;47195 B17664.110;40753 B17664.154;43224 B17664.115;46741 B17664.137;47434 B17664.116;46741 B17664.148;47434 B17664.117;47510 B17664.138;47657 B17664.118;43435 B17664.155;43585 B17664.123;47653 B17664.141;47740 B17664.124;47653 B17664.150;47740 B17664.125;47777 B17664.159;47807 B17664.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (34939) 33554432, degreeTerms% "15515 1;15517 -1;36944 -1;37762 -1;40117 -2;42667 -2;42790 -1;43437 -1;40620 -1;43037 -1;46278 -2;46961 -2;47052 -1;47195 -1;40753 -1;43224 -1;46741 -2;47434 -2;47510 -1;47657 -1;43435 -1;43585 -1;47653 -2;47740 -2;47777 -1;47807 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15515 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1009329) 67108864, degreeTerms% "15515 1;15516 -1;38055 -1;40522 -1;44417 -2;45958 -2;46105 -1;47271 -1;40753 -2;43224 -2;46741 -4;47434 -4;47510 -2;47657 -2;43435 -1;43585 -1;47653 -2;47740 -2;47777 -1;47807 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15516 B17664.94;38055 B17664.156;40522 B17664.111;44417 B17664.135;45958 B17664.112;44417 B17664.147;45958 B17664.113;46105 B17664.136;47271 B17664.114;40753 B17664.154;43224 B17664.115;46741 B17664.137;47434 B17664.116;46741 B17664.148;47434 B17664.117;47510 B17664.138;47657 B17664.118;40753 B17664.157;43224 B17664.119;46741 B17664.139;47434 B17664.120;46741 B17664.149;47434 B17664.121;47510 B17664.140;47657 B17664.122;43435 B17664.155;43585 B17664.123;47653 B17664.141;47740 B17664.124;47653 B17664.150;47740 B17664.125;47777 B17664.159;47807 B17664.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15520 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1433895) 67108864, degreeTerms% "15520 1;15526 -1;30712 -1;34523 -1;34533 -1;36726 -1;37752 -1;42666 -1;42681 -1;43438 -1;37763 -1;42668 -1;42695 -1;43439 -1;43021 -1;46962 -1;46973 -1;47196 -1;40514 -1;45959 -1;45980 -1;47272 -1;43196 -1;47433 -1;47435 -1;47658 -1;43215 -1;47437 -1;47451 -1;47659 -1;43574 -1;47741 -1;47742 -1;47808 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15526 B17664.94;30712 B17664.95;34523 B17664.96;34533 B17664.97;36726 B17664.98;37752 B17664.99;42666 B17664.100;42681 B17664.101;43438 B17664.102;37763 B17664.103;42668 B17664.104;42695 B17664.105;43439 B17664.106;43021 B17664.107;46962 B17664.108;46973 B17664.109;47196 B17664.110;40514 B17664.111;45959 B17664.112;45980 B17664.113;47272 B17664.160;43196 B17664.115;47433 B17664.116;47435 B17664.161;47658 B17664.118;43215 B17664.119;47437 B17664.120;47451 B17664.121;47659 B17664.162;43574 B17664.123;47741 B17664.163;47742 B17664.164;47808 B17664.126"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15520 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1597579) 67108864, degreeTerms% "15520 1;15525 -1;31190 -1;34523 -1;34601 -1;36726 -1;40113 -1;42666 -1;42795 -1;43438 -1;40118 -1;42668 -1;42796 -1;43439 -1;46275 -1;46962 -1;47056 -1;47196 -1;44418 -1;45959 -1;46110 -1;47272 -1;46680 -1;47433 -1;47515 -1;47658 -1;46742 -1;47437 -1;47517 -1;47659 -1;47626 -1;47741 -1;47778 -1;47808 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15525 B17664.94;31190 B17664.127;34523 B17664.96;34601 B17664.128;36726 B17664.98;40113 B17664.129;42666 B17664.100;42795 B17664.130;43438 B17664.102;40118 B17664.131;42668 B17664.104;42796 B17664.132;43439 B17664.106;46275 B17664.133;46962 B17664.108;47056 B17664.134;47196 B17664.110;44418 B17664.135;45959 B17664.112;46110 B17664.136;47272 B17664.160;46680 B17664.137;47433 B17664.116;47515 B17664.138;47658 B17664.118;46742 B17664.139;47437 B17664.120;47517 B17664.140;47659 B17664.162;47626 B17664.141;47741 B17664.163;47778 B17664.159;47808 B17664.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15520 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1872641) 67108864, degreeTerms% "15520 1;15524 -1;31223 -1;34533 -1;34601 -1;36726 -1;40159 -1;42681 -1;42795 -1;43438 -1;40186 -1;42695 -1;42796 -1;43439 -1;46311 -1;46973 -1;47056 -1;47196 -1;44460 -1;45980 -1;46110 -1;47272 -1;46686 -1;47435 -1;47515 -1;47658 -1;46775 -1;47451 -1;47517 -1;47659 -1;47627 -1;47742 -1;47778 -1;47808 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15524 B17664.94;31223 B17664.143;34533 B17664.97;34601 B17664.128;36726 B17664.98;40159 B17664.144;42681 B17664.101;42795 B17664.130;43438 B17664.102;40186 B17664.145;42695 B17664.105;42796 B17664.132;43439 B17664.106;46311 B17664.146;46973 B17664.109;47056 B17664.134;47196 B17664.110;44460 B17664.147;45980 B17664.113;46110 B17664.136;47272 B17664.160;46686 B17664.148;47435 B17664.161;47515 B17664.138;47658 B17664.118;46775 B17664.149;47451 B17664.121;47517 B17664.140;47659 B17664.162;47627 B17664.150;47742 B17664.164;47778 B17664.159;47808 B17664.126"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15520 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1134479) 67108864, degreeTerms% "15520 1;15523 -1;36913 -1;37752 -1;40113 -1;42666 -1;40159 -1;42681 -1;42795 -1;43438 -1;40598 -1;43021 -1;46275 -1;46962 -1;46311 -1;46973 -1;47056 -1;47196 -1;40701 -1;43196 -1;46680 -1;47433 -1;46686 -1;47435 -1;47515 -1;47658 -1;43404 -1;43574 -1;47626 -1;47741 -1;47627 -1;47742 -1;47778 -1;47808 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15523 B17664.94;36913 B17664.152;37752 B17664.99;40113 B17664.129;42666 B17664.100;40159 B17664.144;42681 B17664.101;42795 B17664.130;43438 B17664.102;40598 B17664.153;43021 B17664.107;46275 B17664.133;46962 B17664.108;46311 B17664.146;46973 B17664.109;47056 B17664.134;47196 B17664.110;40701 B17664.154;43196 B17664.115;46680 B17664.137;47433 B17664.116;46686 B17664.148;47435 B17664.161;47515 B17664.138;47658 B17664.118;43404 B17664.155;43574 B17664.123;47626 B17664.141;47741 B17664.163;47627 B17664.150;47742 B17664.164;47778 B17664.159;47808 B17664.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15520 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-831907) 33554432, degreeTerms% "15520 1;15522 -1;36945 -1;37763 -1;40118 -1;42668 -1;40186 -1;42695 -1;42796 -1;43439 -1;40598 -1;43021 -1;46275 -1;46962 -1;46311 -1;46973 -1;47056 -1;47196 -1;40750 -1;43215 -1;46742 -1;47437 -1;46775 -1;47451 -1;47517 -1;47659 -1;43404 -1;43574 -1;47626 -1;47741 -1;47627 -1;47742 -1;47778 -1;47808 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15522 B17664.94;36945 B17664.165;37763 B17664.103;40118 B17664.131;42668 B17664.104;40186 B17664.145;42695 B17664.105;42796 B17664.132;43439 B17664.106;40598 B17664.153;43021 B17664.107;46275 B17664.133;46962 B17664.108;46311 B17664.146;46973 B17664.109;47056 B17664.134;47196 B17664.110;40750 B17664.157;43215 B17664.119;46742 B17664.139;47437 B17664.120;46775 B17664.149;47451 B17664.121;47517 B17664.140;47659 B17664.162;43404 B17664.155;43574 B17664.123;47626 B17664.141;47741 B17664.163;47627 B17664.150;47742 B17664.164;47778 B17664.159;47808 B17664.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15520 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1959375) 67108864, degreeTerms% "15520 1;15521 -1;38050 -1;40514 -1;44418 -1;45959 -1;44460 -1;45980 -1;46110 -1;47272 -1;40701 -1;43196 -1;46680 -1;47433 -1;46686 -1;47435 -1;47515 -1;47658 -1;40750 -1;43215 -1;46742 -1;47437 -1;46775 -1;47451 -1;47517 -1;47659 -1;43404 -1;43574 -1;47626 -1;47741 -1;47627 -1;47742 -1;47778 -1;47808 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15521 B17664.94;38050 B17664.156;40514 B17664.111;44418 B17664.135;45959 B17664.112;44460 B17664.147;45980 B17664.113;46110 B17664.136;47272 B17664.160;40701 B17664.154;43196 B17664.115;46680 B17664.137;47433 B17664.116;46686 B17664.148;47435 B17664.161;47515 B17664.138;47658 B17664.118;40750 B17664.157;43215 B17664.119;46742 B17664.139;47437 B17664.120;46775 B17664.149;47451 B17664.121;47517 B17664.140;47659 B17664.162;43404 B17664.155;43574 B17664.123;47626 B17664.141;47741 B17664.163;47627 B17664.150;47742 B17664.164;47778 B17664.159;47808 B17664.126"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15527 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-955583) 67108864, degreeTerms% "15527 1;15532 -1;30713 -1;34524 -1;34534 -1;36727 -1;37764 -2;42669 -2;42696 -2;43440 -2;43030 -1;46964 -1;46975 -1;47197 -1;40506 -1;45957 -1;45969 -1;47272 -1;43206 -2;47435 -2;47449 -2;47659 -2;43580 -1;47742 -1;47752 -1;47809 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15532 B17664.94;30713 B17664.95;34524 B17664.96;34534 B17664.97;36727 B17664.98;37764 B17664.99;42669 B17664.100;42696 B17664.101;43440 B17664.102;37764 B17664.103;42669 B17664.104;42696 B17664.105;43440 B17664.106;43030 B17664.107;46964 B17664.108;46975 B17664.109;47197 B17664.110;40506 B17664.111;45957 B17664.112;45969 B17664.113;47272 B17664.114;43206 B17664.115;47435 B17664.116;47449 B17664.117;47659 B17664.118;43206 B17664.119;47435 B17664.120;47449 B17664.121;47659 B17664.122;43580 B17664.123;47742 B17664.124;47752 B17664.164;47809 B17664.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15527 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-498391) 67108864, degreeTerms% "15527 1;15531 -1;31191 -1;34524 -1;34602 -1;36727 -1;40119 -2;42669 -2;42797 -2;43440 -2;46279 -1;46964 -1;47057 -1;47197 -1;44414 -1;45957 -1;46108 -1;47272 -1;46738 -2;47435 -2;47516 -2;47659 -2;47644 -1;47742 -1;47779 -1;47809 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15531 B17664.94;31191 B17664.127;34524 B17664.96;34602 B17664.128;36727 B17664.98;40119 B17664.129;42669 B17664.100;42797 B17664.130;43440 B17664.102;40119 B17664.131;42669 B17664.104;42797 B17664.132;43440 B17664.106;46279 B17664.133;46964 B17664.108;47057 B17664.134;47197 B17664.110;44414 B17664.135;45957 B17664.112;46108 B17664.136;47272 B17664.114;46738 B17664.137;47435 B17664.116;47516 B17664.138;47659 B17664.118;46738 B17664.139;47435 B17664.120;47516 B17664.140;47659 B17664.122;47644 B17664.141;47742 B17664.124;47779 B17664.159;47809 B17664.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15527 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-456849) 67108864, degreeTerms% "15527 1;15530 -1;31224 -1;34534 -1;34602 -1;36727 -1;40187 -2;42696 -2;42797 -2;43440 -2;46327 -1;46975 -1;47057 -1;47197 -1;44444 -1;45969 -1;46108 -1;47272 -1;46762 -2;47449 -2;47516 -2;47659 -2;47645 -1;47752 -1;47779 -1;47809 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15530 B17664.94;31224 B17664.143;34534 B17664.97;34602 B17664.128;36727 B17664.98;40187 B17664.144;42696 B17664.101;42797 B17664.130;43440 B17664.102;40187 B17664.145;42696 B17664.105;42797 B17664.132;43440 B17664.106;46327 B17664.146;46975 B17664.109;47057 B17664.134;47197 B17664.110;44444 B17664.147;45969 B17664.113;46108 B17664.136;47272 B17664.114;46762 B17664.148;47449 B17664.117;47516 B17664.138;47659 B17664.118;46762 B17664.149;47449 B17664.121;47516 B17664.140;47659 B17664.122;47645 B17664.150;47752 B17664.164;47779 B17664.159;47809 B17664.126"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15527 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-47331) 4194304, degreeTerms% "15527 1;15529 -1;36946 -1;37764 -1;40119 -1;42669 -1;40187 -1;42696 -1;42797 -1;43440 -1;40617 -1;43030 -1;46279 -1;46964 -1;46327 -1;46975 -1;47057 -1;47197 -1;40735 -1;43206 -1;46738 -1;47435 -1;46762 -1;47449 -1;47516 -1;47659 -1;43426 -1;43580 -1;47644 -1;47742 -1;47645 -1;47752 -1;47779 -1;47809 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15529 B17664.151;36946 B17664.152;37764 B17664.99;40119 B17664.129;42669 B17664.100;40187 B17664.144;42696 B17664.101;42797 B17664.130;43440 B17664.102;40617 B17664.153;43030 B17664.107;46279 B17664.133;46964 B17664.108;46327 B17664.146;46975 B17664.109;47057 B17664.134;47197 B17664.110;40735 B17664.154;43206 B17664.115;46738 B17664.137;47435 B17664.116;46762 B17664.148;47449 B17664.117;47516 B17664.138;47659 B17664.118;43426 B17664.155;43580 B17664.123;47644 B17664.141;47742 B17664.124;47645 B17664.150;47752 B17664.164;47779 B17664.159;47809 B17664.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-47331) 4194304, degreeTerms% "15527 1;15529 -1;36946 -1;37764 -1;40119 -1;42669 -1;40187 -1;42696 -1;42797 -1;43440 -1;40617 -1;43030 -1;46279 -1;46964 -1;46327 -1;46975 -1;47057 -1;47197 -1;40735 -1;43206 -1;46738 -1;47435 -1;46762 -1;47449 -1;47516 -1;47659 -1;43426 -1;43580 -1;47644 -1;47742 -1;47645 -1;47752 -1;47779 -1;47809 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15527 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-217943) 33554432, degreeTerms% "15527 1;15528 -1;38031 -1;40506 -1;44414 -1;45957 -1;44444 -1;45969 -1;46108 -1;47272 -1;40735 -2;43206 -2;46738 -2;47435 -2;46762 -2;47449 -2;47516 -2;47659 -2;43426 -1;43580 -1;47644 -1;47742 -1;47645 -1;47752 -1;47779 -1;47809 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15528 B17664.94;38031 B17664.156;40506 B17664.111;44414 B17664.135;45957 B17664.112;44444 B17664.147;45969 B17664.113;46108 B17664.136;47272 B17664.114;40735 B17664.154;43206 B17664.115;46738 B17664.137;47435 B17664.116;46762 B17664.148;47449 B17664.117;47516 B17664.138;47659 B17664.118;40735 B17664.157;43206 B17664.119;46738 B17664.139;47435 B17664.120;46762 B17664.149;47449 B17664.121;47516 B17664.140;47659 B17664.122;43426 B17664.155;43580 B17664.123;47644 B17664.141;47742 B17664.124;47645 B17664.150;47752 B17664.164;47779 B17664.159;47809 B17664.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17776

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15533 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1131565) 33554432, degreeTerms% "15533 1;15539 -1;30715 -1;34526 -1;34539 -1;36728 -1;37766 -1;42671 -1;42702 -1;43441 -1;37770 -1;42672 -1;42705 -1;43442 -1;43040 -1;46965 -1;46979 -1;47198 -1;40528 -1;45962 -1;45987 -1;47273 -1;43227 -1;47438 -1;47456 -1;47660 -1;43233 -1;47441 -1;47460 -1;47661 -1;43587 -1;47744 -1;47756 -1;47814 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15539 B17664.94;30715 B17664.95;34526 B17664.96;34539 B17664.97;36728 B17664.98;37766 B17664.99;42671 B17664.100;42702 B17664.101;43441 B17664.102;37770 B17664.103;42672 B17664.104;42705 B17664.105;43442 B17664.106;43040 B17664.107;46965 B17664.108;46979 B17664.109;47198 B17664.110;40528 B17664.111;45962 B17664.112;45987 B17664.113;47273 B17664.160;43227 B17664.115;47438 B17664.116;47456 B17664.117;47660 B17664.118;43233 B17664.119;47441 B17664.120;47460 B17664.121;47661 B17664.162;43587 B17664.123;47744 B17664.124;47756 B17664.125;47814 B17664.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15533 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-109597) 4194304, degreeTerms% "15533 1;15538 -1;31186 -1;34526 -1;34594 -1;36728 -1;40096 -1;42671 -1;42786 -1;43441 -1;40110 -1;42672 -1;42787 -1;43442 -1;46258 -1;46965 -1;47049 -1;47198 -1;44412 -1;45962 -1;46103 -1;47273 -1;46666 -1;47438 -1;47506 -1;47660 -1;46736 -1;47441 -1;47509 -1;47661 -1;47626 -1;47744 -1;47778 -1;47814 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15538 B17664.94;31186 B17664.127;34526 B17664.96;34594 B17664.128;36728 B17664.98;40096 B17664.129;42671 B17664.100;42786 B17664.130;43441 B17664.102;40110 B17664.131;42672 B17664.104;42787 B17664.132;43442 B17664.106;46258 B17664.133;46965 B17664.108;47049 B17664.134;47198 B17664.110;44412 B17664.135;45962 B17664.112;46103 B17664.136;47273 B17664.160;46666 B17664.137;47438 B17664.116;47506 B17664.138;47660 B17664.118;46736 B17664.139;47441 B17664.120;47509 B17664.140;47661 B17664.162;47626 B17664.166;47744 B17664.124;47778 B17664.142;47814 B17664.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15533 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-85061) 4194304, degreeTerms% "15533 1;15537 -1;31225 -1;34539 -1;34594 -1;36728 -1;40167 -1;42702 -1;42786 -1;43441 -1;40188 -1;42705 -1;42787 -1;43442 -1;46318 -1;46979 -1;47049 -1;47198 -1;44461 -1;45987 -1;46103 -1;47273 -1;46699 -1;47456 -1;47506 -1;47660 -1;46776 -1;47460 -1;47509 -1;47661 -1;47639 -1;47756 -1;47778 -1;47814 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15537 B17664.94;31225 B17664.143;34539 B17664.97;34594 B17664.128;36728 B17664.98;40167 B17664.144;42702 B17664.101;42786 B17664.130;43441 B17664.102;40188 B17664.145;42705 B17664.105;42787 B17664.132;43442 B17664.106;46318 B17664.146;46979 B17664.109;47049 B17664.134;47198 B17664.110;44461 B17664.147;45987 B17664.113;46103 B17664.136;47273 B17664.160;46699 B17664.148;47456 B17664.117;47506 B17664.138;47660 B17664.118;46776 B17664.149;47460 B17664.121;47509 B17664.140;47661 B17664.162;47639 B17664.167;47756 B17664.125;47778 B17664.142;47814 B17664.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15533 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1816567) 67108864, degreeTerms% "15533 1;15536 -1;36922 -1;37766 -1;40096 -1;42671 -1;40167 -1;42702 -1;42786 -1;43441 -1;40607 -1;43040 -1;46258 -1;46965 -1;46318 -1;46979 -1;47049 -1;47198 -1;40720 -1;43227 -1;46666 -1;47438 -1;46699 -1;47456 -1;47506 -1;47660 -1;43415 -1;43587 -1;47626 -1;47744 -1;47639 -1;47756 -1;47778 -1;47814 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15536 B17664.94;36922 B17664.152;37766 B17664.99;40096 B17664.129;42671 B17664.100;40167 B17664.144;42702 B17664.101;42786 B17664.130;43441 B17664.102;40607 B17664.153;43040 B17664.107;46258 B17664.133;46965 B17664.108;46318 B17664.146;46979 B17664.109;47049 B17664.134;47198 B17664.110;40720 B17664.154;43227 B17664.115;46666 B17664.137;47438 B17664.116;46699 B17664.148;47456 B17664.117;47506 B17664.138;47660 B17664.118;43415 B17664.155;43587 B17664.123;47626 B17664.166;47744 B17664.124;47639 B17664.167;47756 B17664.125;47778 B17664.142;47814 B17664.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15533 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1068549) 33554432, degreeTerms% "15533 1;15535 -1;36947 -1;37770 -1;40110 -1;42672 -1;40188 -1;42705 -1;42787 -1;43442 -1;40607 -1;43040 -1;46258 -1;46965 -1;46318 -1;46979 -1;47049 -1;47198 -1;40754 -1;43233 -1;46736 -1;47441 -1;46776 -1;47460 -1;47509 -1;47661 -1;43415 -1;43587 -1;47626 -1;47744 -1;47639 -1;47756 -1;47778 -1;47814 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15535 B17664.94;36947 B17664.165;37770 B17664.103;40110 B17664.131;42672 B17664.104;40188 B17664.145;42705 B17664.105;42787 B17664.132;43442 B17664.106;40607 B17664.153;43040 B17664.107;46258 B17664.133;46965 B17664.108;46318 B17664.146;46979 B17664.109;47049 B17664.134;47198 B17664.110;40754 B17664.157;43233 B17664.119;46736 B17664.139;47441 B17664.120;46776 B17664.149;47460 B17664.121;47509 B17664.140;47661 B17664.162;43415 B17664.155;43587 B17664.123;47626 B17664.166;47744 B17664.124;47639 B17664.167;47756 B17664.125;47778 B17664.142;47814 B17664.126"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15533 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-696901) 33554432, degreeTerms% "15533 1;15534 -1;38057 -1;40528 -1;44412 -1;45962 -1;44461 -1;45987 -1;46103 -1;47273 -1;40720 -1;43227 -1;46666 -1;47438 -1;46699 -1;47456 -1;47506 -1;47660 -1;40754 -1;43233 -1;46736 -1;47441 -1;46776 -1;47460 -1;47509 -1;47661 -1;43415 -1;43587 -1;47626 -1;47744 -1;47639 -1;47756 -1;47778 -1;47814 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15534 B17664.94;38057 B17664.156;40528 B17664.111;44412 B17664.135;45962 B17664.112;44461 B17664.147;45987 B17664.113;46103 B17664.136;47273 B17664.160;40720 B17664.154;43227 B17664.115;46666 B17664.137;47438 B17664.116;46699 B17664.148;47456 B17664.117;47506 B17664.138;47660 B17664.118;40754 B17664.157;43233 B17664.119;46736 B17664.139;47441 B17664.120;46776 B17664.149;47460 B17664.121;47509 B17664.140;47661 B17664.162;43415 B17664.155;43587 B17664.123;47626 B17664.166;47744 B17664.124;47639 B17664.167;47756 B17664.125;47778 B17664.142;47814 B17664.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15540 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-745719) 33554432, degreeTerms% "15540 1;15545 -1;30716 -1;34527 -1;34540 -1;36729 -1;37771 -2;42673 -2;42706 -2;43443 -2;43043 -1;46967 -1;46980 -1;47199 -1;40524 -1;45961 -1;45985 -1;47273 -1;43230 -2;47439 -2;47459 -2;47661 -2;43589 -1;47745 -1;47757 -1;47815 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15545 B17664.94;30716 B17664.95;34527 B17664.96;34540 B17664.97;36729 B17664.98;37771 B17664.99;42673 B17664.100;42706 B17664.101;43443 B17664.102;37771 B17664.103;42673 B17664.104;42706 B17664.105;43443 B17664.106;43043 B17664.107;46967 B17664.108;46980 B17664.109;47199 B17664.110;40524 B17664.111;45961 B17664.112;45985 B17664.113;47273 B17664.114;43230 B17664.115;47439 B17664.116;47459 B17664.117;47661 B17664.118;43230 B17664.119;47439 B17664.120;47459 B17664.121;47661 B17664.122;43589 B17664.123;47745 B17664.124;47757 B17664.125;47815 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15540 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1177891) 67108864, degreeTerms% "15540 1;15544 -1;31187 -1;34527 -1;34595 -1;36729 -1;40111 -2;42673 -2;42789 -2;43443 -2;46272 -1;46967 -1;47051 -1;47199 -1;44401 -1;45961 -1;46091 -1;47273 -1;46726 -2;47439 -2;47508 -2;47661 -2;47644 -1;47745 -1;47779 -1;47815 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15544 B17664.94;31187 B17664.127;34527 B17664.96;34595 B17664.128;36729 B17664.98;40111 B17664.129;42673 B17664.100;42789 B17664.130;43443 B17664.102;40111 B17664.131;42673 B17664.104;42789 B17664.132;43443 B17664.106;46272 B17664.133;46967 B17664.108;47051 B17664.134;47199 B17664.110;44401 B17664.135;45961 B17664.112;46091 B17664.136;47273 B17664.114;46726 B17664.137;47439 B17664.116;47508 B17664.138;47661 B17664.118;46726 B17664.139;47439 B17664.120;47508 B17664.140;47661 B17664.122;47644 B17664.166;47745 B17664.124;47779 B17664.142;47815 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15540 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1082965) 67108864, degreeTerms% "15540 1;15543 -1;31226 -1;34540 -1;34595 -1;36729 -1;40189 -2;42706 -2;42789 -2;43443 -2;46328 -1;46980 -1;47051 -1;47199 -1;44450 -1;45985 -1;46091 -1;47273 -1;46767 -2;47459 -2;47508 -2;47661 -2;47651 -1;47757 -1;47779 -1;47815 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15543 B17664.94;31226 B17664.143;34540 B17664.97;34595 B17664.128;36729 B17664.98;40189 B17664.144;42706 B17664.101;42789 B17664.130;43443 B17664.102;40189 B17664.145;42706 B17664.105;42789 B17664.132;43443 B17664.106;46328 B17664.146;46980 B17664.109;47051 B17664.134;47199 B17664.110;44450 B17664.147;45985 B17664.113;46091 B17664.136;47273 B17664.114;46767 B17664.148;47459 B17664.117;47508 B17664.138;47661 B17664.118;46767 B17664.149;47459 B17664.121;47508 B17664.140;47661 B17664.122;47651 B17664.167;47757 B17664.125;47779 B17664.142;47815 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15540 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-930321) 67108864, degreeTerms% "15540 1;15542 -1;36948 -1;37771 -1;40111 -1;42673 -1;40189 -1;42706 -1;42789 -1;43443 -1;40621 -1;43043 -1;46272 -1;46967 -1;46328 -1;46980 -1;47051 -1;47199 -1;40741 -1;43230 -1;46726 -1;47439 -1;46767 -1;47459 -1;47508 -1;47661 -1;43430 -1;43589 -1;47644 -1;47745 -1;47651 -1;47757 -1;47779 -1;47815 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15542 B17664.151;36948 B17664.152;37771 B17664.99;40111 B17664.129;42673 B17664.100;40189 B17664.144;42706 B17664.101;42789 B17664.130;43443 B17664.102;40621 B17664.153;43043 B17664.107;46272 B17664.133;46967 B17664.108;46328 B17664.146;46980 B17664.109;47051 B17664.134;47199 B17664.110;40741 B17664.154;43230 B17664.115;46726 B17664.137;47439 B17664.116;46767 B17664.148;47459 B17664.117;47508 B17664.138;47661 B17664.118;43430 B17664.155;43589 B17664.123;47644 B17664.166;47745 B17664.124;47651 B17664.167;47757 B17664.125;47779 B17664.142;47815 B17664.126"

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-930321) 67108864, degreeTerms% "15540 1;15542 -1;36948 -1;37771 -1;40111 -1;42673 -1;40189 -1;42706 -1;42789 -1;43443 -1;40621 -1;43043 -1;46272 -1;46967 -1;46328 -1;46980 -1;47051 -1;47199 -1;40741 -1;43230 -1;46726 -1;47439 -1;46767 -1;47459 -1;47508 -1;47661 -1;43430 -1;43589 -1;47644 -1;47745 -1;47651 -1;47757 -1;47779 -1;47815 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15540 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-531893) 33554432, degreeTerms% "15540 1;15541 -1;38038 -1;40524 -1;44401 -1;45961 -1;44450 -1;45985 -1;46091 -1;47273 -1;40741 -2;43230 -2;46726 -2;47439 -2;46767 -2;47459 -2;47508 -2;47661 -2;43430 -1;43589 -1;47644 -1;47745 -1;47651 -1;47757 -1;47779 -1;47815 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15541 B17664.94;38038 B17664.156;40524 B17664.111;44401 B17664.135;45961 B17664.112;44450 B17664.147;45985 B17664.113;46091 B17664.136;47273 B17664.114;40741 B17664.154;43230 B17664.115;46726 B17664.137;47439 B17664.116;46767 B17664.148;47459 B17664.117;47508 B17664.138;47661 B17664.118;40741 B17664.157;43230 B17664.119;46726 B17664.139;47439 B17664.120;46767 B17664.149;47459 B17664.121;47508 B17664.140;47661 B17664.122;43430 B17664.155;43589 B17664.123;47644 B17664.166;47745 B17664.124;47651 B17664.167;47757 B17664.125;47779 B17664.142;47815 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15546 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-318975) 16777216, degreeTerms% "15546 1;15552 -1;30717 -1;34529 -1;34536 -1;36730 -1;37767 -1;42675 -1;42698 -1;43444 -1;37772 -1;42678 -1;42699 -1;43445 -1;43041 -1;46968 -1;46976 -1;47200 -1;40529 -1;45966 -1;45983 -1;47274 -1;43228 -1;47442 -1;47452 -1;47662 -1;43234 -1;47446 -1;47455 -1;47663 -1;43588 -1;47748 -1;47754 -1;47816 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15552 B17664.94;30717 B17664.95;34529 B17664.96;34536 B17664.97;36730 B17664.98;37767 B17664.99;42675 B17664.100;42698 B17664.101;43444 B17664.102;37772 B17664.103;42678 B17664.104;42699 B17664.105;43445 B17664.106;43041 B17664.107;46968 B17664.108;46976 B17664.109;47200 B17664.110;40529 B17664.111;45966 B17664.112;45983 B17664.113;47274 B17664.160;43228 B17664.115;47442 B17664.116;47452 B17664.117;47662 B17664.118;43234 B17664.119;47446 B17664.120;47455 B17664.121;47663 B17664.162;43588 B17664.123;47748 B17664.124;47754 B17664.125;47816 B17664.126"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15546 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-512861) 33554432, degreeTerms% "15546 1;15551 -1;31192 -1;34529 -1;34598 -1;36730 -1;40114 -1;42675 -1;42791 -1;43444 -1;40120 -1;42678 -1;42792 -1;43445 -1;46276 -1;46968 -1;47053 -1;47200 -1;44419 -1;45966 -1;46106 -1;47274 -1;46693 -1;47442 -1;47511 -1;47662 -1;46743 -1;47446 -1;47514 -1;47663 -1;47637 -1;47748 -1;47781 -1;47816 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15551 B17664.94;31192 B17664.127;34529 B17664.96;34598 B17664.128;36730 B17664.98;40114 B17664.129;42675 B17664.100;42791 B17664.130;43444 B17664.102;40120 B17664.131;42678 B17664.104;42792 B17664.132;43445 B17664.106;46276 B17664.133;46968 B17664.108;47053 B17664.134;47200 B17664.110;44419 B17664.135;45966 B17664.112;46106 B17664.136;47274 B17664.160;46693 B17664.137;47442 B17664.116;47511 B17664.138;47662 B17664.118;46743 B17664.139;47446 B17664.120;47514 B17664.140;47663 B17664.162;47637 B17664.166;47748 B17664.124;47781 B17664.142;47816 B17664.126"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15546 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1337267) 67108864, degreeTerms% "15546 1;15550 -1;31199 -1;34536 -1;34598 -1;36730 -1;40104 -1;42698 -1;42791 -1;43444 -1;40129 -1;42699 -1;42792 -1;43445 -1;46268 -1;46976 -1;47053 -1;47200 -1;44427 -1;45983 -1;46106 -1;47274 -1;46672 -1;47452 -1;47511 -1;47662 -1;46749 -1;47455 -1;47514 -1;47663 -1;47628 -1;47754 -1;47781 -1;47816 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15550 B17664.94;31199 B17664.143;34536 B17664.97;34598 B17664.128;36730 B17664.98;40104 B17664.144;42698 B17664.101;42791 B17664.130;43444 B17664.102;40129 B17664.145;42699 B17664.105;42792 B17664.132;43445 B17664.106;46268 B17664.146;46976 B17664.109;47053 B17664.134;47200 B17664.110;44427 B17664.147;45983 B17664.113;46106 B17664.136;47274 B17664.160;46672 B17664.148;47452 B17664.117;47511 B17664.138;47662 B17664.118;46749 B17664.149;47455 B17664.121;47514 B17664.140;47663 B17664.162;47628 B17664.167;47754 B17664.125;47781 B17664.142;47816 B17664.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15546 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-407163) 16777216, degreeTerms% "15546 1;15549 -1;36923 -1;37767 -1;40114 -1;42675 -1;40104 -1;42698 -1;42791 -1;43444 -1;40608 -1;43041 -1;46276 -1;46968 -1;46268 -1;46976 -1;47053 -1;47200 -1;40721 -1;43228 -1;46693 -1;47442 -1;46672 -1;47452 -1;47511 -1;47662 -1;43416 -1;43588 -1;47637 -1;47748 -1;47628 -1;47754 -1;47781 -1;47816 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15549 B17664.94;36923 B17664.168;37767 B17664.99;40114 B17664.129;42675 B17664.100;40104 B17664.144;42698 B17664.101;42791 B17664.130;43444 B17664.102;40608 B17664.169;43041 B17664.107;46276 B17664.133;46968 B17664.108;46268 B17664.146;46976 B17664.109;47053 B17664.134;47200 B17664.110;40721 B17664.170;43228 B17664.115;46693 B17664.137;47442 B17664.116;46672 B17664.148;47452 B17664.117;47511 B17664.138;47662 B17664.118;43416 B17664.171;43588 B17664.123;47637 B17664.166;47748 B17664.124;47628 B17664.167;47754 B17664.125;47781 B17664.142;47816 B17664.126"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17776
end
