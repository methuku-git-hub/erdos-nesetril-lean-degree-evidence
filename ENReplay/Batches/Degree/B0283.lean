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
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayCompact.Counts7Part130
public import EN.Certificate.ReplayDegreeMaskMoves.Rows18048
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P028
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P066
public import ENReplay.Keys.P070
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076
public import ENReplay.Keys.P077
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows18112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15848 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-455319) 33554432, degreeTerms% "15848 1;15852 -1;36993 -1;37840 -1;40763 -1;43326 -1;40785 -1;43336 -1;43441 -1;43620 -1;40796 -2;43345 -2;46787 -2;47565 -2;46815 -2;47579 -2;47660 -2;47810 -2;43462 -1;43627 -1;47674 -1;47822 -1;47685 -1;47830 -1;47867 -1;47883 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15852 B18048.103;36993 B18048.104;37840 B18048.105;40763 B18048.106;43326 B18048.107;40785 B18048.108;43336 B18048.109;43441 B18048.110;43620 B18048.111;40796 B18048.112;43345 B18048.113;46787 B18048.114;47565 B18048.115;46815 B18048.116;47579 B18048.117;47660 B18048.118;47810 B18048.119;40796 B18048.120;43345 B18048.121;46787 B18048.122;47565 B18048.123;46815 B18048.124;47579 B18048.125;47660 B18048.126;47810 B18048.127;43462 B18048.128;43627 B18048.129;47674 B18048.175;47822 B18048.131;47685 B18048.176;47830 B18048.133;47867 B18048.154;47883 B18048.135"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-455319) 33554432, degreeTerms% "15848 1;15852 -1;36993 -1;37840 -1;40763 -1;43326 -1;40785 -1;43336 -1;43441 -1;43620 -1;40796 -2;43345 -2;46787 -2;47565 -2;46815 -2;47579 -2;47660 -2;47810 -2;43462 -1;43627 -1;47674 -1;47822 -1;47685 -1;47830 -1;47867 -1;47883 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15848 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1329769) 67108864, degreeTerms% "15848 1;15851 -1;38066 -1;40763 -2;43326 -1;40835 -1;43441 -2;43620 -1;44643 -2;46787 -4;47565 -2;47061 -2;47660 -4;47810 -2;47089 -1;47674 -2;47822 -1;47785 -1;47867 -2;47883 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15851 B18048.153;38066 B18048.137;40763 B18048.106;40763 B18048.138;43326 B18048.107;40835 B18048.139;43441 B18048.110;43441 B18048.140;43620 B18048.111;44643 B18048.141;46787 B18048.114;46787 B18048.142;47565 B18048.115;47061 B18048.143;47660 B18048.118;47660 B18048.144;47810 B18048.119;44643 B18048.145;46787 B18048.122;46787 B18048.146;47565 B18048.123;47061 B18048.147;47660 B18048.126;47660 B18048.148;47810 B18048.127;47089 B18048.149;47674 B18048.175;47674 B18048.182;47822 B18048.131;47785 B18048.151;47867 B18048.154;47867 B18048.178;47883 B18048.135"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15848 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1605747) 67108864, degreeTerms% "15848 1;15850 -1;38095 -1;40785 -2;43336 -1;40835 -1;43441 -2;43620 -1;44675 -2;46815 -4;47579 -2;47061 -2;47660 -4;47810 -2;47100 -1;47685 -2;47830 -1;47785 -1;47867 -2;47883 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15850 B18048.153;38095 B18048.163;40785 B18048.108;40785 B18048.156;43336 B18048.109;40835 B18048.139;43441 B18048.110;43441 B18048.140;43620 B18048.111;44675 B18048.164;46815 B18048.116;46815 B18048.158;47579 B18048.117;47061 B18048.143;47660 B18048.118;47660 B18048.144;47810 B18048.119;44675 B18048.165;46815 B18048.124;46815 B18048.160;47579 B18048.125;47061 B18048.147;47660 B18048.126;47660 B18048.148;47810 B18048.127;47100 B18048.166;47685 B18048.176;47685 B18048.183;47830 B18048.133;47785 B18048.151;47867 B18048.154;47867 B18048.178;47883 B18048.135"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15848 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-340659) 16777216, degreeTerms% "15848 1;15849 -1;38100 -1;40796 -2;43345 -1;44643 -1;46787 -2;47565 -1;44675 -1;46815 -2;47579 -1;47061 -1;47660 -2;47810 -1;40862 -1;43462 -2;43627 -1;47089 -1;47674 -2;47822 -1;47100 -1;47685 -2;47830 -1;47785 -1;47867 -2;47883 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15849 B18048.167;38100 B18048.168;40796 B18048.112;40796 B18048.157;43345 B18048.113;44643 B18048.141;46787 B18048.114;46787 B18048.142;47565 B18048.115;44675 B18048.164;46815 B18048.116;46815 B18048.158;47579 B18048.117;47061 B18048.143;47660 B18048.118;47660 B18048.144;47810 B18048.119;40862 B18048.169;43462 B18048.128;43462 B18048.161;43627 B18048.129;47089 B18048.149;47674 B18048.175;47674 B18048.182;47822 B18048.131;47100 B18048.166;47685 B18048.176;47685 B18048.183;47830 B18048.133;47785 B18048.151;47867 B18048.154;47867 B18048.178;47883 B18048.135"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-340659) 16777216, degreeTerms% "15848 1;15849 -1;38100 -1;40796 -2;43345 -1;44643 -1;46787 -2;47565 -1;44675 -1;46815 -2;47579 -1;47061 -1;47660 -2;47810 -1;40862 -1;43462 -2;43627 -1;47089 -1;47674 -2;47822 -1;47100 -1;47685 -2;47830 -1;47785 -1;47867 -2;47883 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15853 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-232169) 33554432, degreeTerms% "15853 1;15856 -1;36994 -1;37841 -1;40766 -1;43327 -2;40782 -1;43444 -1;43621 -1;40797 -2;43346 -2;46793 -2;47567 -4;46809 -2;47662 -2;47811 -2;43463 -1;43628 -1;47676 -1;47824 -2;47683 -1;47868 -1;47884 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15856 B18048.184;36994 B18048.104;37841 B18048.105;40766 B18048.106;43327 B18048.107;40782 B18048.108;43327 B18048.185;43444 B18048.110;43621 B18048.111;40797 B18048.112;43346 B18048.113;46793 B18048.114;47567 B18048.115;46809 B18048.116;47567 B18048.186;47662 B18048.118;47811 B18048.119;40797 B18048.120;43346 B18048.121;46793 B18048.122;47567 B18048.123;46809 B18048.124;47567 B18048.187;47662 B18048.126;47811 B18048.127;43463 B18048.128;43628 B18048.129;47676 B18048.175;47824 B18048.131;47683 B18048.176;47824 B18048.188;47868 B18048.154;47884 B18048.135"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15853 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-232169) 33554432, degreeTerms% "15853 1;15856 -1;36994 -1;37841 -1;40782 -1;43327 -2;40766 -1;43444 -1;43621 -1;40797 -2;43346 -2;46809 -2;47567 -4;46793 -2;47662 -2;47811 -2;43463 -1;43628 -1;47683 -1;47824 -2;47676 -1;47868 -1;47884 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15856 B18048.184;36994 B18048.104;37841 B18048.105;40766 B18048.106;43327 B18048.107;40782 B18048.108;43327 B18048.185;43444 B18048.110;43621 B18048.111;40797 B18048.112;43346 B18048.113;46793 B18048.114;47567 B18048.115;46809 B18048.116;47567 B18048.186;47662 B18048.118;47811 B18048.119;40797 B18048.120;43346 B18048.121;46793 B18048.122;47567 B18048.123;46809 B18048.124;47567 B18048.187;47662 B18048.126;47811 B18048.127;43463 B18048.128;43628 B18048.129;47676 B18048.175;47824 B18048.131;47683 B18048.176;47824 B18048.188;47868 B18048.154;47884 B18048.135"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15853 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-43785) 16777216, degreeTerms% "15853 1;15855 -1;38072 -1;40766 -1;40782 -1;43327 -1;40839 -1;43444 -2;43621 -1;44653 -2;46793 -2;46809 -2;47567 -2;47065 -2;47662 -4;47811 -2;47093 -1;47676 -1;47683 -1;47824 -1;47788 -1;47868 -2;47884 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15855 B18048.184;38072 B18048.137;40766 B18048.106;40782 B18048.138;43327 B18048.107;40839 B18048.139;43444 B18048.110;43444 B18048.189;43621 B18048.111;44653 B18048.141;46793 B18048.114;46809 B18048.142;47567 B18048.115;47065 B18048.143;47662 B18048.118;47662 B18048.190;47811 B18048.119;44653 B18048.145;46793 B18048.122;46809 B18048.146;47567 B18048.123;47065 B18048.147;47662 B18048.126;47662 B18048.191;47811 B18048.127;47093 B18048.149;47676 B18048.175;47683 B18048.182;47824 B18048.131;47788 B18048.151;47868 B18048.154;47868 B18048.192;47884 B18048.135"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15853 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-43785) 16777216, degreeTerms% "15853 1;15855 -1;38072 -1;40782 -1;40766 -1;43327 -1;40839 -1;43444 -2;43621 -1;44653 -2;46809 -2;46793 -2;47567 -2;47065 -2;47662 -4;47811 -2;47093 -1;47683 -1;47676 -1;47824 -1;47788 -1;47868 -2;47884 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15855 B18048.184;38072 B18048.137;40766 B18048.106;40782 B18048.138;43327 B18048.107;40839 B18048.139;43444 B18048.110;43444 B18048.189;43621 B18048.111;44653 B18048.141;46793 B18048.114;46809 B18048.142;47567 B18048.115;47065 B18048.143;47662 B18048.118;47662 B18048.190;47811 B18048.119;44653 B18048.145;46793 B18048.122;46809 B18048.146;47567 B18048.123;47065 B18048.147;47662 B18048.126;47662 B18048.191;47811 B18048.127;47093 B18048.149;47676 B18048.175;47683 B18048.182;47824 B18048.131;47788 B18048.151;47868 B18048.154;47868 B18048.192;47884 B18048.135"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15853 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-416399) 33554432, degreeTerms% "15853 1;15854 -1;38101 -1;40797 -2;43346 -1;44653 -2;46793 -2;46809 -2;47567 -2;47065 -1;47662 -2;47811 -1;40863 -1;43463 -2;43628 -1;47093 -2;47676 -2;47683 -2;47824 -2;47788 -1;47868 -2;47884 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15854 B18048.167;38101 B18048.168;40797 B18048.112;40797 B18048.193;43346 B18048.113;44653 B18048.141;46793 B18048.114;46809 B18048.142;47567 B18048.115;44653 B18048.194;46809 B18048.116;46793 B18048.158;47567 B18048.186;47065 B18048.143;47662 B18048.118;47662 B18048.190;47811 B18048.119;40863 B18048.169;43463 B18048.128;43463 B18048.195;43628 B18048.129;47093 B18048.149;47676 B18048.175;47683 B18048.182;47824 B18048.131;47093 B18048.196;47683 B18048.176;47676 B18048.183;47824 B18048.188;47788 B18048.151;47868 B18048.154;47868 B18048.192;47884 B18048.135"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-416399) 33554432, degreeTerms% "15853 1;15854 -1;38101 -1;40797 -2;43346 -1;44653 -2;46793 -2;46809 -2;47567 -2;47065 -1;47662 -2;47811 -1;40863 -1;43463 -2;43628 -1;47093 -2;47676 -2;47683 -2;47824 -2;47788 -1;47868 -2;47884 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15857 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-571195) 16777216, degreeTerms% "15857 1;15860 -1;36995 -1;37842 -1;40767 -1;43328 -2;40786 -1;43337 -2;43447 -1;43622 -2;40791 -1;46790 -1;47566 -1;46812 -1;47568 -2;47664 -1;47812 -2;40795 -1;46794 -1;46816 -1;47580 -1;47665 -1;47813 -2;43458 -1;47671 -1;47680 -1;47869 -1;47885 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15860 B18048.197;36995 B18048.104;37842 B18048.105;40767 B18048.106;43328 B18048.107;40786 B18048.108;43337 B18048.109;43447 B18048.110;43622 B18048.111;40791 B18048.112;43328 B18048.198;46790 B18048.114;47566 B18048.115;46812 B18048.116;47568 B18048.199;47664 B18048.118;47812 B18048.119;40795 B18048.120;43337 B18048.200;46794 B18048.122;47568 B18048.123;46816 B18048.124;47580 B18048.125;47665 B18048.126;47813 B18048.127;43458 B18048.128;43622 B18048.201;47671 B18048.175;47812 B18048.202;47680 B18048.176;47813 B18048.188;47869 B18048.177;47885 B18048.135"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15857 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-571195) 16777216, degreeTerms% "15857 1;15860 -1;36995 -1;37842 -1;40791 -1;43328 -2;40795 -1;43337 -2;43458 -1;43622 -2;40767 -1;46790 -1;47566 -1;46794 -1;47568 -2;47671 -1;47812 -2;40786 -1;46812 -1;46816 -1;47580 -1;47680 -1;47813 -2;43447 -1;47664 -1;47665 -1;47869 -1;47885 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15860 B18048.197;36995 B18048.104;37842 B18048.105;40767 B18048.106;43328 B18048.107;40786 B18048.108;43337 B18048.109;43447 B18048.110;43622 B18048.111;40791 B18048.112;43328 B18048.198;46790 B18048.114;47566 B18048.115;46812 B18048.116;47568 B18048.199;47664 B18048.118;47812 B18048.119;40795 B18048.120;43337 B18048.200;46794 B18048.122;47568 B18048.123;46816 B18048.124;47580 B18048.125;47665 B18048.126;47813 B18048.127;43458 B18048.128;43622 B18048.201;47671 B18048.175;47812 B18048.202;47680 B18048.176;47813 B18048.188;47869 B18048.177;47885 B18048.135"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15857 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1743965) 67108864, degreeTerms% "15857 1;15859 -1;38073 -1;40767 -1;40791 -1;43328 -1;40844 -1;43447 -1;43458 -1;43622 -1;44647 -1;46790 -2;47566 -1;47069 -2;47664 -2;47671 -2;47812 -2;44654 -1;46794 -1;46812 -1;47568 -1;47073 -1;47665 -1;47680 -1;47813 -1;47791 -1;47869 -2;47885 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15859 B18048.197;38073 B18048.137;40767 B18048.106;40791 B18048.138;43328 B18048.107;40844 B18048.139;43447 B18048.110;43458 B18048.140;43622 B18048.111;44647 B18048.141;46790 B18048.114;46790 B18048.203;47566 B18048.115;47069 B18048.143;47664 B18048.118;47671 B18048.204;47812 B18048.119;44654 B18048.145;46794 B18048.122;46812 B18048.205;47568 B18048.123;47073 B18048.147;47665 B18048.126;47680 B18048.206;47813 B18048.127;47069 B18048.207;47671 B18048.175;47664 B18048.150;47812 B18048.202;47791 B18048.151;47869 B18048.177;47869 B18048.208;47885 B18048.135"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15857 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-659221) 16777216, degreeTerms% "15857 1;15858 -1;38096 -1;40786 -1;40795 -1;43337 -1;40844 -1;43447 -1;43458 -1;43622 -1;44654 -1;46812 -1;46794 -1;47568 -1;47069 -1;47664 -1;47671 -1;47812 -1;44676 -1;46816 -2;47580 -1;47073 -2;47665 -2;47680 -2;47813 -2;47791 -1;47869 -2;47885 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15858 B18048.197;38096 B18048.163;40786 B18048.108;40795 B18048.156;43337 B18048.109;40844 B18048.139;43447 B18048.110;43458 B18048.140;43622 B18048.111;44654 B18048.209;46812 B18048.116;46794 B18048.174;47568 B18048.199;47069 B18048.143;47664 B18048.118;47671 B18048.204;47812 B18048.119;44676 B18048.165;46816 B18048.124;46816 B18048.210;47580 B18048.125;47073 B18048.147;47665 B18048.126;47680 B18048.206;47813 B18048.127;47073 B18048.196;47680 B18048.176;47665 B18048.162;47813 B18048.188;47791 B18048.151;47869 B18048.177;47869 B18048.208;47885 B18048.135"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15857 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1743965) 67108864, degreeTerms% "15857 1;15859 -1;38073 -1;40791 -1;40767 -1;43328 -1;44647 -1;46790 -2;47566 -1;44654 -1;46812 -1;46794 -1;47568 -1;47069 -2;47664 -2;47671 -2;47812 -2;40844 -1;43458 -1;43447 -1;43622 -1;47073 -1;47680 -1;47665 -1;47813 -1;47791 -1;47869 -2;47885 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15859 B18048.197;38073 B18048.137;40767 B18048.106;40791 B18048.138;43328 B18048.107;40844 B18048.139;43447 B18048.110;43458 B18048.140;43622 B18048.111;44647 B18048.141;46790 B18048.114;46790 B18048.203;47566 B18048.115;47069 B18048.143;47664 B18048.118;47671 B18048.204;47812 B18048.119;44654 B18048.145;46794 B18048.122;46812 B18048.205;47568 B18048.123;47073 B18048.147;47665 B18048.126;47680 B18048.206;47813 B18048.127;47069 B18048.207;47671 B18048.175;47664 B18048.150;47812 B18048.202;47791 B18048.151;47869 B18048.177;47869 B18048.208;47885 B18048.135"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15857 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-659221) 16777216, degreeTerms% "15857 1;15858 -1;38096 -1;40795 -1;40786 -1;43337 -1;44654 -1;46794 -1;46812 -1;47568 -1;44676 -1;46816 -2;47580 -1;47073 -2;47665 -2;47680 -2;47813 -2;40844 -1;43458 -1;43447 -1;43622 -1;47069 -1;47671 -1;47664 -1;47812 -1;47791 -1;47869 -2;47885 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15858 B18048.197;38096 B18048.163;40786 B18048.108;40795 B18048.156;43337 B18048.109;40844 B18048.139;43447 B18048.110;43458 B18048.140;43622 B18048.111;44654 B18048.209;46812 B18048.116;46794 B18048.174;47568 B18048.199;47069 B18048.143;47664 B18048.118;47671 B18048.204;47812 B18048.119;44676 B18048.165;46816 B18048.124;46816 B18048.210;47580 B18048.125;47073 B18048.147;47665 B18048.126;47680 B18048.206;47813 B18048.127;47073 B18048.196;47680 B18048.176;47665 B18048.162;47813 B18048.188;47791 B18048.151;47869 B18048.177;47869 B18048.208;47885 B18048.135"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15861 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-490057) 16777216, degreeTerms% "15861 1;15867 -1;36996 -1;37844 -1;40764 -1;43330 -1;40787 -1;43341 -1;43442 -1;43623 -1;40792 -1;43348 -1;46786 -1;47570 -1;46813 -1;47585 -1;47660 -1;47814 -1;40798 -1;43351 -1;46788 -1;47571 -1;46817 -1;47587 -1;47661 -1;47815 -1;43459 -1;43629 -1;47670 -1;47825 -1;47681 -1;47832 -1;47867 -1;47886 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15867 B18048.153;36996 B18048.104;37844 B18048.105;40764 B18048.106;43330 B18048.107;40787 B18048.108;43341 B18048.109;43442 B18048.110;43623 B18048.111;40792 B18048.112;43348 B18048.113;46786 B18048.114;47570 B18048.115;46813 B18048.116;47585 B18048.117;47660 B18048.180;47814 B18048.119;40798 B18048.120;43351 B18048.121;46788 B18048.122;47571 B18048.123;46817 B18048.124;47587 B18048.125;47661 B18048.181;47815 B18048.127;43459 B18048.128;43629 B18048.129;47670 B18048.175;47825 B18048.131;47681 B18048.176;47832 B18048.133;47867 B18048.177;47886 B18048.135"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15861 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1273279) 67108864, degreeTerms% "15861 1;15866 -1;37004 -1;37844 -1;40808 -1;43330 -1;40827 -1;43341 -1;43470 -1;43623 -1;40817 -1;43348 -1;46826 -1;47570 -1;46845 -1;47585 -1;47687 -1;47814 -1;40830 -1;43351 -1;46832 -1;47571 -1;46854 -1;47587 -1;47689 -1;47815 -1;43482 -1;43629 -1;47694 -1;47825 -1;47703 -1;47832 -1;47872 -1;47886 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15866 B18048.153;37004 B18048.155;37844 B18048.105;40808 B18048.138;43330 B18048.107;40827 B18048.156;43341 B18048.109;43470 B18048.140;43623 B18048.111;40817 B18048.157;43348 B18048.113;46826 B18048.142;47570 B18048.115;46845 B18048.174;47585 B18048.117;47687 B18048.144;47814 B18048.119;40830 B18048.159;43351 B18048.121;46832 B18048.146;47571 B18048.123;46854 B18048.160;47587 B18048.125;47689 B18048.148;47815 B18048.127;43482 B18048.161;43629 B18048.129;47694 B18048.182;47825 B18048.131;47703 B18048.183;47832 B18048.133;47872 B18048.211;47886 B18048.135"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15861 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1803097) 67108864, degreeTerms% "15861 1;15865 -1;38067 -1;40764 -1;40808 -1;43330 -1;40836 -1;43442 -1;43470 -1;43623 -1;44636 -1;46786 -1;46826 -1;47570 -1;47049 -1;47660 -1;47687 -1;47814 -1;44644 -1;46788 -1;46832 -1;47571 -1;47062 -1;47661 -1;47689 -1;47815 -1;47056 -1;47670 -1;47694 -1;47825 -1;47778 -1;47867 -1;47872 -1;47886 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15865 B18048.153;38067 B18048.137;40764 B18048.106;40808 B18048.138;43330 B18048.107;40836 B18048.139;43442 B18048.110;43470 B18048.140;43623 B18048.111;44636 B18048.141;46786 B18048.114;46826 B18048.142;47570 B18048.115;47049 B18048.143;47660 B18048.180;47687 B18048.144;47814 B18048.119;44644 B18048.145;46788 B18048.122;46832 B18048.146;47571 B18048.123;47062 B18048.147;47661 B18048.181;47689 B18048.148;47815 B18048.127;47056 B18048.149;47670 B18048.175;47694 B18048.182;47825 B18048.131;47778 B18048.151;47867 B18048.177;47872 B18048.211;47886 B18048.135"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15861 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1363557) 67108864, degreeTerms% "15861 1;15864 -1;38097 -1;40787 -1;40827 -1;43341 -1;40836 -1;43442 -1;43470 -1;43623 -1;44662 -1;46813 -1;46845 -1;47585 -1;47049 -1;47660 -1;47687 -1;47814 -1;44677 -1;46817 -1;46854 -1;47587 -1;47062 -1;47661 -1;47689 -1;47815 -1;47081 -1;47681 -1;47703 -1;47832 -1;47778 -1;47867 -1;47872 -1;47886 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15864 B18048.153;38097 B18048.163;40787 B18048.108;40827 B18048.156;43341 B18048.109;40836 B18048.139;43442 B18048.110;43470 B18048.140;43623 B18048.111;44662 B18048.173;46813 B18048.116;46845 B18048.174;47585 B18048.117;47049 B18048.143;47660 B18048.180;47687 B18048.144;47814 B18048.119;44677 B18048.165;46817 B18048.124;46854 B18048.160;47587 B18048.125;47062 B18048.147;47661 B18048.181;47689 B18048.148;47815 B18048.127;47081 B18048.166;47681 B18048.176;47703 B18048.183;47832 B18048.133;47778 B18048.151;47867 B18048.177;47872 B18048.211;47886 B18048.135"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15861 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-693183) 33554432, degreeTerms% "15861 1;15863 -1;38080 -1;40792 -1;40817 -1;43348 -1;44636 -1;46786 -1;46826 -1;47570 -1;44662 -1;46813 -1;46845 -1;47585 -1;47049 -1;47660 -1;47687 -1;47814 -1;40852 -1;43459 -1;43482 -1;43629 -1;47056 -1;47670 -1;47694 -1;47825 -1;47081 -1;47681 -1;47703 -1;47832 -1;47778 -1;47867 -1;47872 -1;47886 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15863 B18048.153;38080 B18048.168;40792 B18048.112;40817 B18048.157;43348 B18048.113;44636 B18048.141;46786 B18048.114;46826 B18048.142;47570 B18048.115;44662 B18048.173;46813 B18048.116;46845 B18048.174;47585 B18048.117;47049 B18048.143;47660 B18048.180;47687 B18048.144;47814 B18048.119;40852 B18048.169;43459 B18048.128;43482 B18048.161;43629 B18048.129;47056 B18048.149;47670 B18048.175;47694 B18048.182;47825 B18048.131;47081 B18048.166;47681 B18048.176;47703 B18048.183;47832 B18048.133;47778 B18048.151;47867 B18048.177;47872 B18048.211;47886 B18048.135"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15861 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-695959) 33554432, degreeTerms% "15861 1;15862 -1;38102 -1;40798 -1;40830 -1;43351 -1;44644 -1;46788 -1;46832 -1;47571 -1;44677 -1;46817 -1;46854 -1;47587 -1;47062 -1;47661 -1;47689 -1;47815 -1;40852 -1;43459 -1;43482 -1;43629 -1;47056 -1;47670 -1;47694 -1;47825 -1;47081 -1;47681 -1;47703 -1;47832 -1;47778 -1;47867 -1;47872 -1;47886 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15862 B18048.153;38102 B18048.212;40798 B18048.120;40830 B18048.159;43351 B18048.121;44644 B18048.145;46788 B18048.122;46832 B18048.146;47571 B18048.123;44677 B18048.165;46817 B18048.124;46854 B18048.160;47587 B18048.125;47062 B18048.147;47661 B18048.181;47689 B18048.148;47815 B18048.127;40852 B18048.169;43459 B18048.128;43482 B18048.161;43629 B18048.129;47056 B18048.149;47670 B18048.175;47694 B18048.182;47825 B18048.131;47081 B18048.166;47681 B18048.176;47703 B18048.183;47832 B18048.133;47778 B18048.151;47867 B18048.177;47872 B18048.211;47886 B18048.135"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15868 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2729557) 67108864, degreeTerms% "15868 1;15874 -1;36997 -1;37845 -1;40768 -1;43332 -1;40783 -1;43339 -1;43445 -1;43624 -1;40793 -1;43349 -1;46791 -1;47573 -1;46808 -1;47582 -1;47662 -1;47816 -1;40799 -1;43352 -1;46795 -1;47575 -1;46810 -1;47583 -1;47663 -1;47817 -1;43460 -1;43630 -1;47672 -1;47827 -1;47679 -1;47831 -1;47868 -1;47887 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15874 B18048.153;36997 B18048.104;37845 B18048.105;40768 B18048.106;43332 B18048.107;40783 B18048.108;43339 B18048.109;43445 B18048.110;43624 B18048.111;40793 B18048.112;43349 B18048.113;46791 B18048.114;47573 B18048.115;46808 B18048.116;47582 B18048.117;47662 B18048.180;47816 B18048.119;40799 B18048.120;43352 B18048.121;46795 B18048.122;47575 B18048.123;46810 B18048.124;47583 B18048.125;47663 B18048.181;47817 B18048.127;43460 B18048.128;43630 B18048.129;47672 B18048.175;47827 B18048.131;47679 B18048.176;47831 B18048.133;47868 B18048.177;47887 B18048.135"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15868 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2518117) 67108864, degreeTerms% "15868 1;15873 -1;37005 -1;37845 -1;40812 -1;43332 -1;40816 -1;43339 -1;43473 -1;43624 -1;40818 -1;43349 -1;46835 -1;47573 -1;46829 -1;47582 -1;47691 -1;47816 -1;40831 -1;43352 -1;46839 -1;47575 -1;46844 -1;47583 -1;47693 -1;47817 -1;43483 -1;43630 -1;47701 -1;47827 -1;47696 -1;47831 -1;47874 -1;47887 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15873 B18048.153;37005 B18048.155;37845 B18048.105;40812 B18048.138;43332 B18048.107;40816 B18048.156;43339 B18048.109;43473 B18048.140;43624 B18048.111;40818 B18048.193;43349 B18048.113;46835 B18048.142;47573 B18048.115;46829 B18048.158;47582 B18048.117;47691 B18048.144;47816 B18048.119;40831 B18048.159;43352 B18048.121;46839 B18048.146;47575 B18048.123;46844 B18048.160;47583 B18048.125;47693 B18048.148;47817 B18048.127;43483 B18048.195;43630 B18048.129;47701 B18048.182;47827 B18048.131;47696 B18048.183;47831 B18048.133;47874 B18048.178;47887 B18048.135"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15868 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-129235) 4194304, degreeTerms% "15868 1;15872 -1;38074 -1;40768 -1;40812 -1;43332 -1;40840 -1;43445 -1;43473 -1;43624 -1;44648 -1;46791 -1;46835 -1;47573 -1;47053 -1;47662 -1;47691 -1;47816 -1;44655 -1;46795 -1;46839 -1;47575 -1;47066 -1;47663 -1;47693 -1;47817 -1;47078 -1;47672 -1;47701 -1;47827 -1;47781 -1;47868 -1;47874 -1;47887 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15872 B18048.153;38074 B18048.137;40768 B18048.106;40812 B18048.138;43332 B18048.107;40840 B18048.139;43445 B18048.110;43473 B18048.140;43624 B18048.111;44648 B18048.141;46791 B18048.114;46835 B18048.142;47573 B18048.115;47053 B18048.213;47662 B18048.180;47691 B18048.144;47816 B18048.119;44655 B18048.145;46795 B18048.122;46839 B18048.146;47575 B18048.123;47066 B18048.147;47663 B18048.181;47693 B18048.148;47817 B18048.127;47078 B18048.149;47672 B18048.175;47701 B18048.182;47827 B18048.131;47781 B18048.214;47868 B18048.177;47874 B18048.178;47887 B18048.135"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15868 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1655861) 67108864, degreeTerms% "15868 1;15871 -1;38079 -1;40783 -1;40816 -1;43339 -1;40840 -1;43445 -1;43473 -1;43624 -1;44640 -1;46808 -1;46829 -1;47582 -1;47053 -1;47662 -1;47691 -1;47816 -1;44661 -1;46810 -1;46844 -1;47583 -1;47066 -1;47663 -1;47693 -1;47817 -1;47059 -1;47679 -1;47696 -1;47831 -1;47781 -1;47868 -1;47874 -1;47887 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15871 B18048.153;38079 B18048.163;40783 B18048.108;40816 B18048.156;43339 B18048.109;40840 B18048.139;43445 B18048.110;43473 B18048.140;43624 B18048.111;44640 B18048.164;46808 B18048.116;46829 B18048.158;47582 B18048.117;47053 B18048.213;47662 B18048.180;47691 B18048.144;47816 B18048.119;44661 B18048.165;46810 B18048.124;46844 B18048.160;47583 B18048.125;47066 B18048.147;47663 B18048.181;47693 B18048.148;47817 B18048.127;47059 B18048.166;47679 B18048.176;47696 B18048.183;47831 B18048.133;47781 B18048.214;47868 B18048.177;47874 B18048.178;47887 B18048.135"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15868 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2210751) 67108864, degreeTerms% "15868 1;15870 -1;38081 -1;40793 -1;40818 -1;43349 -1;44648 -1;46791 -1;46835 -1;47573 -1;44640 -1;46808 -1;46829 -1;47582 -1;47053 -1;47662 -1;47691 -1;47816 -1;40853 -1;43460 -1;43483 -1;43630 -1;47078 -1;47672 -1;47701 -1;47827 -1;47059 -1;47679 -1;47696 -1;47831 -1;47781 -1;47868 -1;47874 -1;47887 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15870 B18048.153;38081 B18048.215;40793 B18048.112;40818 B18048.193;43349 B18048.113;44648 B18048.141;46791 B18048.114;46835 B18048.142;47573 B18048.115;44640 B18048.164;46808 B18048.116;46829 B18048.158;47582 B18048.117;47053 B18048.213;47662 B18048.180;47691 B18048.144;47816 B18048.119;40853 B18048.216;43460 B18048.128;43483 B18048.195;43630 B18048.129;47078 B18048.149;47672 B18048.175;47701 B18048.182;47827 B18048.131;47059 B18048.166;47679 B18048.176;47696 B18048.183;47831 B18048.133;47781 B18048.214;47868 B18048.177;47874 B18048.178;47887 B18048.135"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15868 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1941923) 67108864, degreeTerms% "15868 1;15869 -1;38103 -1;40799 -1;40831 -1;43352 -1;44655 -1;46795 -1;46839 -1;47575 -1;44661 -1;46810 -1;46844 -1;47583 -1;47066 -1;47663 -1;47693 -1;47817 -1;40853 -1;43460 -1;43483 -1;43630 -1;47078 -1;47672 -1;47701 -1;47827 -1;47059 -1;47679 -1;47696 -1;47831 -1;47781 -1;47868 -1;47874 -1;47887 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15869 B18048.153;38103 B18048.212;40799 B18048.120;40831 B18048.159;43352 B18048.121;44655 B18048.145;46795 B18048.122;46839 B18048.146;47575 B18048.123;44661 B18048.165;46810 B18048.124;46844 B18048.160;47583 B18048.125;47066 B18048.147;47663 B18048.181;47693 B18048.148;47817 B18048.127;40853 B18048.216;43460 B18048.128;43483 B18048.195;43630 B18048.129;47078 B18048.149;47672 B18048.175;47701 B18048.182;47827 B18048.131;47059 B18048.166;47679 B18048.176;47696 B18048.183;47831 B18048.133;47781 B18048.214;47868 B18048.177;47874 B18048.178;47887 B18048.135"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15875 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1612831) 67108864, degreeTerms% "15875 1;15878 -1;37006 -1;37849 -1;40813 -2;43358 -2;40832 -2;43365 -2;43476 -2;43631 -2;46825 -1;47594 -1;46840 -2;47598 -2;47686 -2;47834 -2;46855 -1;47606 -1;47697 -2;47841 -2;47870 -1;47888 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15878 B18048.103;37006 B18048.104;37849 B18048.105;40813 B18048.106;43358 B18048.107;40832 B18048.108;43365 B18048.109;43476 B18048.110;43631 B18048.111;40813 B18048.112;43358 B18048.113;46825 B18048.114;47594 B18048.115;46840 B18048.170;47598 B18048.171;47686 B18048.180;47834 B18048.119;40832 B18048.120;43365 B18048.121;46840 B18048.122;47598 B18048.123;46855 B18048.124;47606 B18048.125;47697 B18048.181;47841 B18048.127;43476 B18048.128;43631 B18048.129;47686 B18048.175;47834 B18048.131;47697 B18048.176;47841 B18048.133;47870 B18048.177;47888 B18048.135"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1612831) 67108864, degreeTerms% "15875 1;15878 -1;37006 -1;37849 -1;40813 -2;43358 -2;40832 -2;43365 -2;43476 -2;43631 -2;46825 -1;47594 -1;46840 -2;47598 -2;47686 -2;47834 -2;46855 -1;47606 -1;47697 -2;47841 -2;47870 -1;47888 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows18128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15875 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1763415) 67108864, degreeTerms% "15875 1;15877 -1;38075 -1;40813 -2;43358 -1;40845 -1;43476 -2;43631 -1;44635 -1;46825 -2;47594 -1;47048 -2;47686 -4;47834 -2;44656 -1;46840 -2;47598 -1;47074 -1;47697 -2;47841 -1;47776 -1;47870 -2;47888 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15877 B18048.172;38075 B18048.137;40813 B18048.106;40813 B18048.138;43358 B18048.107;40845 B18048.139;43476 B18048.110;43476 B18048.140;43631 B18048.111;44635 B18048.141;46825 B18048.114;46825 B18048.142;47594 B18048.115;47048 B18048.143;47686 B18048.180;47686 B18048.204;47834 B18048.119;44656 B18048.145;46840 B18048.122;46840 B18048.146;47598 B18048.123;47074 B18048.147;47697 B18048.181;47697 B18048.206;47841 B18048.127;47048 B18048.149;47686 B18048.175;47686 B18048.182;47834 B18048.131;47776 B18048.151;47870 B18048.177;47870 B18048.211;47888 B18048.135"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15875 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-383221) 16777216, degreeTerms% "15875 1;15876 -1;38104 -1;40832 -2;43365 -1;40845 -1;43476 -2;43631 -1;44656 -1;46840 -2;47598 -1;47048 -1;47686 -2;47834 -1;44678 -1;46855 -2;47606 -1;47074 -2;47697 -4;47841 -2;47776 -1;47870 -2;47888 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15876 B18048.172;38104 B18048.163;40832 B18048.108;40832 B18048.156;43365 B18048.109;40845 B18048.139;43476 B18048.110;43476 B18048.140;43631 B18048.111;44656 B18048.173;46840 B18048.170;46840 B18048.174;47598 B18048.171;47048 B18048.143;47686 B18048.180;47686 B18048.204;47834 B18048.119;44678 B18048.165;46855 B18048.124;46855 B18048.160;47606 B18048.125;47074 B18048.147;47697 B18048.181;47697 B18048.206;47841 B18048.127;47074 B18048.166;47697 B18048.176;47697 B18048.183;47841 B18048.133;47776 B18048.151;47870 B18048.177;47870 B18048.211;47888 B18048.135"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15875 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1763415) 67108864, degreeTerms% "15875 1;15877 -1;38075 -1;40813 -2;43358 -1;44635 -1;46825 -2;47594 -1;44656 -1;46840 -2;47598 -1;47048 -2;47686 -4;47834 -2;40845 -1;43476 -2;43631 -1;47074 -1;47697 -2;47841 -1;47776 -1;47870 -2;47888 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15877 B18048.172;38075 B18048.137;40813 B18048.106;40813 B18048.138;43358 B18048.107;40845 B18048.139;43476 B18048.110;43476 B18048.140;43631 B18048.111;44635 B18048.141;46825 B18048.114;46825 B18048.142;47594 B18048.115;47048 B18048.143;47686 B18048.180;47686 B18048.204;47834 B18048.119;44656 B18048.145;46840 B18048.122;46840 B18048.146;47598 B18048.123;47074 B18048.147;47697 B18048.181;47697 B18048.206;47841 B18048.127;47048 B18048.149;47686 B18048.175;47686 B18048.182;47834 B18048.131;47776 B18048.151;47870 B18048.177;47870 B18048.211;47888 B18048.135"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15875 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-383221) 16777216, degreeTerms% "15875 1;15876 -1;38104 -1;40832 -2;43365 -1;44656 -1;46840 -2;47598 -1;44678 -1;46855 -2;47606 -1;47074 -2;47697 -4;47841 -2;40845 -1;43476 -2;43631 -1;47048 -1;47686 -2;47834 -1;47776 -1;47870 -2;47888 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15876 B18048.172;38104 B18048.163;40832 B18048.108;40832 B18048.156;43365 B18048.109;40845 B18048.139;43476 B18048.110;43476 B18048.140;43631 B18048.111;44656 B18048.173;46840 B18048.170;46840 B18048.174;47598 B18048.171;47048 B18048.143;47686 B18048.180;47686 B18048.204;47834 B18048.119;44678 B18048.165;46855 B18048.124;46855 B18048.160;47606 B18048.125;47074 B18048.147;47697 B18048.181;47697 B18048.206;47841 B18048.127;47074 B18048.166;47697 B18048.176;47697 B18048.183;47841 B18048.133;47776 B18048.151;47870 B18048.177;47870 B18048.211;47888 B18048.135"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15879 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1513361) 67108864, degreeTerms% "15879 1;15883 -1;37007 -1;37850 -1;40814 -1;43359 -1;40833 -1;43366 -1;43477 -1;43632 -1;40819 -2;43361 -2;46827 -2;47595 -2;46846 -2;47602 -2;47688 -2;47836 -2;43479 -1;43633 -1;47690 -1;47837 -1;47699 -1;47842 -1;47871 -1;47889 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15883 B18048.103;37007 B18048.104;37850 B18048.105;40814 B18048.106;43359 B18048.107;40833 B18048.108;43366 B18048.109;43477 B18048.110;43632 B18048.111;40819 B18048.112;43361 B18048.113;46827 B18048.114;47595 B18048.115;46846 B18048.170;47602 B18048.171;47688 B18048.180;47836 B18048.119;40819 B18048.120;43361 B18048.121;46827 B18048.122;47595 B18048.123;46846 B18048.217;47602 B18048.218;47688 B18048.181;47836 B18048.127;43479 B18048.128;43633 B18048.129;47690 B18048.175;47837 B18048.131;47699 B18048.176;47842 B18048.133;47871 B18048.177;47889 B18048.135"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1513361) 67108864, degreeTerms% "15879 1;15883 -1;37007 -1;37850 -1;40814 -1;43359 -1;40833 -1;43366 -1;43477 -1;43632 -1;40819 -2;43361 -2;46827 -2;47595 -2;46846 -2;47602 -2;47688 -2;47836 -2;43479 -1;43633 -1;47690 -1;47837 -1;47699 -1;47842 -1;47871 -1;47889 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15879 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1547221) 67108864, degreeTerms% "15879 1;15882 -1;38076 -1;40814 -2;43359 -1;40846 -1;43477 -2;43632 -1;44637 -2;46827 -4;47595 -2;47050 -2;47688 -4;47836 -2;47052 -1;47690 -2;47837 -1;47777 -1;47871 -2;47889 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15882 B18048.153;38076 B18048.137;40814 B18048.106;40814 B18048.138;43359 B18048.107;40846 B18048.139;43477 B18048.110;43477 B18048.140;43632 B18048.111;44637 B18048.141;46827 B18048.114;46827 B18048.142;47595 B18048.115;47050 B18048.143;47688 B18048.180;47688 B18048.204;47836 B18048.119;44637 B18048.145;46827 B18048.122;46827 B18048.146;47595 B18048.123;47050 B18048.147;47688 B18048.181;47688 B18048.206;47836 B18048.127;47052 B18048.149;47690 B18048.175;47690 B18048.182;47837 B18048.131;47777 B18048.151;47871 B18048.177;47871 B18048.211;47889 B18048.135"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15879 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-932537) 33554432, degreeTerms% "15879 1;15881 -1;38105 -1;40833 -2;43366 -1;40846 -1;43477 -2;43632 -1;44663 -2;46846 -4;47602 -2;47050 -2;47688 -4;47836 -2;47076 -1;47699 -2;47842 -1;47777 -1;47871 -2;47889 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15881 B18048.153;38105 B18048.163;40833 B18048.108;40833 B18048.156;43366 B18048.109;40846 B18048.139;43477 B18048.110;43477 B18048.140;43632 B18048.111;44663 B18048.173;46846 B18048.170;46846 B18048.174;47602 B18048.171;47050 B18048.143;47688 B18048.180;47688 B18048.204;47836 B18048.119;44663 B18048.219;46846 B18048.217;46846 B18048.210;47602 B18048.218;47050 B18048.147;47688 B18048.181;47688 B18048.206;47836 B18048.127;47076 B18048.166;47699 B18048.176;47699 B18048.183;47842 B18048.133;47777 B18048.151;47871 B18048.177;47871 B18048.211;47889 B18048.135"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15879 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1482907) 67108864, degreeTerms% "15879 1;15880 -1;38082 -1;40819 -2;43361 -1;44637 -1;46827 -2;47595 -1;44663 -1;46846 -2;47602 -1;47050 -1;47688 -2;47836 -1;40848 -1;43479 -2;43633 -1;47052 -1;47690 -2;47837 -1;47076 -1;47699 -2;47842 -1;47777 -1;47871 -2;47889 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15880 B18048.167;38082 B18048.168;40819 B18048.112;40819 B18048.157;43361 B18048.113;44637 B18048.141;46827 B18048.114;46827 B18048.142;47595 B18048.115;44663 B18048.173;46846 B18048.170;46846 B18048.174;47602 B18048.171;47050 B18048.143;47688 B18048.180;47688 B18048.204;47836 B18048.119;40848 B18048.169;43479 B18048.128;43479 B18048.161;43633 B18048.129;47052 B18048.149;47690 B18048.175;47690 B18048.182;47837 B18048.131;47076 B18048.166;47699 B18048.176;47699 B18048.183;47842 B18048.133;47777 B18048.151;47871 B18048.177;47871 B18048.211;47889 B18048.135"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1482907) 67108864, degreeTerms% "15879 1;15880 -1;38082 -1;40819 -2;43361 -1;44637 -1;46827 -2;47595 -1;44663 -1;46846 -2;47602 -1;47050 -1;47688 -2;47836 -1;40848 -1;43479 -2;43633 -1;47052 -1;47690 -2;47837 -1;47076 -1;47699 -2;47842 -1;47777 -1;47871 -2;47889 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (3, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15884 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-235947) 67108864, degreeTerms% "15884 1;15886 -1;37008 -1;37851 -1;40820 -4;43362 -4;43480 -2;43634 -2;46830 -2;47597 -2;46842 -2;47600 -2;47692 -4;47839 -4;47873 -1;47890 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15886 B18048.103;37008 B18048.104;37851 B18048.105;40820 B18048.106;43362 B18048.107;40820 B18048.220;43362 B18048.221;43480 B18048.110;43634 B18048.111;40820 B18048.112;43362 B18048.113;46830 B18048.114;47597 B18048.115;46842 B18048.116;47600 B18048.117;47692 B18048.180;47839 B18048.119;40820 B18048.222;43362 B18048.223;46842 B18048.122;47600 B18048.123;46830 B18048.124;47597 B18048.125;47692 B18048.224;47839 B18048.225;43480 B18048.128;43634 B18048.129;47692 B18048.175;47839 B18048.131;47692 B18048.226;47839 B18048.227;47873 B18048.177;47890 B18048.135"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-235947) 67108864, degreeTerms% "15884 1;15886 -1;37008 -1;37851 -1;40820 -4;43362 -4;43480 -2;43634 -2;46830 -2;47597 -2;46842 -2;47600 -2;47692 -4;47839 -4;47873 -1;47890 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (3, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15884 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-155385) 33554432, degreeTerms% "15884 1;15885 -1;38083 -1;40820 -2;43362 -1;40849 -1;43480 -2;43634 -1;44641 -1;46830 -2;47597 -1;47054 -3;47692 -6;47839 -3;44658 -1;46842 -2;47600 -1;47780 -1;47873 -2;47890 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15885 B18048.136;38083 B18048.137;40820 B18048.106;40820 B18048.138;43362 B18048.107;40849 B18048.139;43480 B18048.110;43480 B18048.140;43634 B18048.111;44641 B18048.141;46830 B18048.114;46830 B18048.142;47597 B18048.115;47054 B18048.143;47692 B18048.180;47692 B18048.204;47839 B18048.119;44658 B18048.145;46842 B18048.122;46842 B18048.146;47600 B18048.123;47054 B18048.228;47692 B18048.224;47692 B18048.229;47839 B18048.225;47054 B18048.149;47692 B18048.175;47692 B18048.182;47839 B18048.131;47780 B18048.151;47873 B18048.177;47873 B18048.211;47890 B18048.135"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (3, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15884 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-155385) 33554432, degreeTerms% "15884 1;15885 -1;38083 -1;40820 -2;43362 -1;40849 -1;43480 -2;43634 -1;44658 -1;46842 -2;47600 -1;47054 -3;47692 -6;47839 -3;44641 -1;46830 -2;47597 -1;47780 -1;47873 -2;47890 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15885 B18048.136;38083 B18048.137;40820 B18048.106;40820 B18048.138;43362 B18048.107;40849 B18048.139;43480 B18048.110;43480 B18048.140;43634 B18048.111;44641 B18048.141;46830 B18048.114;46830 B18048.142;47597 B18048.115;47054 B18048.143;47692 B18048.180;47692 B18048.204;47839 B18048.119;44658 B18048.145;46842 B18048.122;46842 B18048.146;47600 B18048.123;47054 B18048.228;47692 B18048.224;47692 B18048.229;47839 B18048.225;47054 B18048.149;47692 B18048.175;47692 B18048.182;47839 B18048.131;47780 B18048.151;47873 B18048.177;47873 B18048.211;47890 B18048.135"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (3, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15884 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-155385) 33554432, degreeTerms% "15884 1;15885 -1;38083 -1;40820 -2;43362 -1;44641 -1;46830 -2;47597 -1;44658 -1;46842 -2;47600 -1;47054 -3;47692 -6;47839 -3;40849 -1;43480 -2;43634 -1;47780 -1;47873 -2;47890 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15885 B18048.136;38083 B18048.137;40820 B18048.106;40820 B18048.138;43362 B18048.107;40849 B18048.139;43480 B18048.110;43480 B18048.140;43634 B18048.111;44641 B18048.141;46830 B18048.114;46830 B18048.142;47597 B18048.115;47054 B18048.143;47692 B18048.180;47692 B18048.204;47839 B18048.119;44658 B18048.145;46842 B18048.122;46842 B18048.146;47600 B18048.123;47054 B18048.228;47692 B18048.224;47692 B18048.229;47839 B18048.225;47054 B18048.149;47692 B18048.175;47692 B18048.182;47839 B18048.131;47780 B18048.151;47873 B18048.177;47873 B18048.211;47890 B18048.135"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨15871, (2, 4), (3, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15884 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-155385) 33554432, degreeTerms% "15884 1;15885 -1;38083 -1;40820 -2;43362 -1;44658 -1;46842 -2;47600 -1;44641 -1;46830 -2;47597 -1;47054 -3;47692 -6;47839 -3;40849 -1;43480 -2;43634 -1;47780 -1;47873 -2;47890 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15885 B18048.136;38083 B18048.137;40820 B18048.106;40820 B18048.138;43362 B18048.107;40849 B18048.139;43480 B18048.110;43480 B18048.140;43634 B18048.111;44641 B18048.141;46830 B18048.114;46830 B18048.142;47597 B18048.115;47054 B18048.143;47692 B18048.180;47692 B18048.204;47839 B18048.119;44658 B18048.145;46842 B18048.122;46842 B18048.146;47600 B18048.123;47054 B18048.228;47692 B18048.224;47692 B18048.229;47839 B18048.225;47054 B18048.149;47692 B18048.175;47692 B18048.182;47839 B18048.131;47780 B18048.151;47873 B18048.177;47873 B18048.211;47890 B18048.135"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15887 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4315397) 67108864, degreeTerms% "15887 1;15890 -1;38106 -1;40864 -1;40870 -2;43489 -2;43498 -1;43635 -1;44725 -2;47101 -2;47122 -4;47708 -4;47716 -2;47845 -2;47203 -1;47799 -1;47819 -2;47875 -2;47880 -1;47891 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15890 B18048.230;38106 B18048.231;40864 B18048.232;40870 B18048.233;43489 B18048.234;40870 B18048.235;43489 B18048.236;43498 B18048.237;43635 B18048.238;44725 B18048.239;47101 B18048.240;47122 B18048.241;47708 B18048.242;47122 B18048.243;47708 B18048.244;47716 B18048.245;47845 B18048.246;44725 B18048.247;47101 B18048.248;47122 B18048.249;47708 B18048.250;47122 B18048.251;47708 B18048.252;47716 B18048.253;47845 B18048.254;47203 B18048.255;47799 B18048.256;47819 B18048.257;47875 B18048.258;47819 B18048.259;47875 B18048.260;47880 B18048.261;47891 B18048.262"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4315397) 67108864, degreeTerms% "15887 1;15890 -1;38106 -1;40864 -1;40870 -2;43489 -2;43498 -1;43635 -1;44725 -2;47101 -2;47122 -4;47708 -4;47716 -2;47845 -2;47203 -1;47799 -1;47819 -2;47875 -2;47880 -1;47891 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15887 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1861687) 33554432, degreeTerms% "15887 1;15889 -1;38123 -1;40870 -2;43489 -1;40894 -1;43498 -2;43635 -1;44757 -2;47122 -4;47708 -2;47159 -2;47716 -4;47845 -2;47226 -1;47819 -2;47875 -1;47844 -1;47880 -2;47891 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15889 B18048.263;38123 B18048.264;40870 B18048.233;40870 B18048.265;43489 B18048.234;40894 B18048.266;43498 B18048.237;43498 B18048.267;43635 B18048.238;44757 B18048.268;47122 B18048.241;47122 B18048.269;47708 B18048.242;47159 B18048.270;47716 B18048.245;47716 B18048.271;47845 B18048.246;44757 B18048.272;47122 B18048.249;47122 B18048.273;47708 B18048.250;47159 B18048.274;47716 B18048.253;47716 B18048.275;47845 B18048.254;47226 B18048.276;47819 B18048.257;47819 B18048.277;47875 B18048.258;47844 B18048.278;47880 B18048.261;47880 B18048.279;47891 B18048.262"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1861687) 33554432, degreeTerms% "15887 1;15889 -1;38123 -1;40870 -2;43489 -1;40894 -1;43498 -2;43635 -1;44757 -2;47122 -4;47708 -2;47159 -2;47716 -4;47845 -2;47226 -1;47819 -2;47875 -1;47844 -1;47880 -2;47891 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15887 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-617893) 16777216, degreeTerms% "15887 1;15888 -1;43713 -1;44725 -2;47101 -1;44757 -2;47122 -4;47708 -2;47159 -1;47716 -2;47845 -1;44774 -1;47203 -2;47799 -1;47226 -2;47819 -4;47875 -2;47844 -1;47880 -2;47891 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15888 B18048.280;43713 B18048.281;44725 B18048.239;44725 B18048.282;47101 B18048.240;44757 B18048.268;47122 B18048.241;47122 B18048.269;47708 B18048.242;44757 B18048.283;47122 B18048.243;47122 B18048.284;47708 B18048.244;47159 B18048.270;47716 B18048.245;47716 B18048.271;47845 B18048.246;44774 B18048.285;47203 B18048.255;47203 B18048.286;47799 B18048.256;47226 B18048.276;47819 B18048.257;47819 B18048.277;47875 B18048.258;47226 B18048.287;47819 B18048.259;47819 B18048.288;47875 B18048.260;47844 B18048.278;47880 B18048.261;47880 B18048.279;47891 B18048.262"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-617893) 16777216, degreeTerms% "15887 1;15888 -1;43713 -1;44725 -2;47101 -1;44757 -2;47122 -4;47708 -2;47159 -1;47716 -2;47845 -1;44774 -1;47203 -2;47799 -1;47226 -2;47819 -4;47875 -2;47844 -1;47880 -2;47891 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15891 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3291571) 67108864, degreeTerms% "15891 1;15895 -1;38107 -1;40865 -2;43490 -1;40871 -1;43491 -2;43636 -1;44726 -2;47103 -4;47709 -2;47123 -2;47710 -4;47846 -2;47204 -1;47801 -2;47876 -1;47820 -1;47877 -2;47892 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15895 B18048.289;38107 B18048.231;40865 B18048.232;40865 B18048.233;43490 B18048.234;40871 B18048.235;43491 B18048.236;43491 B18048.237;43636 B18048.238;44726 B18048.239;47103 B18048.240;47103 B18048.241;47709 B18048.242;47123 B18048.243;47710 B18048.244;47710 B18048.245;47846 B18048.246;44726 B18048.247;47103 B18048.248;47103 B18048.249;47709 B18048.250;47123 B18048.251;47710 B18048.252;47710 B18048.253;47846 B18048.254;47204 B18048.255;47801 B18048.256;47801 B18048.257;47876 B18048.258;47820 B18048.259;47877 B18048.290;47877 B18048.261;47892 B18048.262"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15891 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-226953) 8388608, degreeTerms% "15891 1;15894 -1;38110 -1;40865 -1;40874 -1;43490 -1;40878 -1;43491 -1;43501 -1;43636 -1;44732 -2;47103 -2;47126 -2;47709 -2;47133 -2;47710 -2;47720 -2;47846 -2;47209 -1;47801 -1;47822 -1;47876 -1;47828 -1;47877 -1;47883 -1;47892 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15894 B18048.291;38110 B18048.292;40865 B18048.232;40874 B18048.265;43490 B18048.234;40878 B18048.293;43491 B18048.236;43501 B18048.267;43636 B18048.238;44732 B18048.282;47103 B18048.240;47126 B18048.269;47709 B18048.242;47133 B18048.284;47710 B18048.244;47720 B18048.271;47846 B18048.246;44732 B18048.294;47103 B18048.248;47126 B18048.273;47709 B18048.250;47133 B18048.295;47710 B18048.252;47720 B18048.275;47846 B18048.254;47209 B18048.286;47801 B18048.256;47822 B18048.277;47876 B18048.258;47828 B18048.288;47877 B18048.290;47883 B18048.279;47892 B18048.262"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-226953) 8388608, degreeTerms% "15891 1;15894 -1;38110 -1;40865 -1;40874 -1;43490 -1;40878 -1;43491 -1;43501 -1;43636 -1;44732 -2;47103 -2;47126 -2;47709 -2;47133 -2;47710 -2;47720 -2;47846 -2;47209 -1;47801 -1;47822 -1;47876 -1;47828 -1;47877 -1;47883 -1;47892 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15891 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-272867) 33554432, degreeTerms% "15891 1;15893 -1;38124 -1;40871 -1;40878 -2;43491 -2;43501 -1;43636 -1;44758 -2;47123 -2;47133 -4;47710 -4;47720 -2;47846 -2;47227 -1;47820 -1;47828 -2;47877 -2;47883 -1;47892 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15893 B18048.289;38124 B18048.296;40871 B18048.235;40878 B18048.293;43491 B18048.236;40878 B18048.266;43491 B18048.237;43501 B18048.267;43636 B18048.238;44758 B18048.283;47123 B18048.243;47133 B18048.284;47710 B18048.244;47133 B18048.270;47710 B18048.245;47720 B18048.271;47846 B18048.246;44758 B18048.297;47123 B18048.251;47133 B18048.295;47710 B18048.252;47133 B18048.274;47710 B18048.253;47720 B18048.275;47846 B18048.254;47227 B18048.287;47820 B18048.259;47828 B18048.288;47877 B18048.290;47828 B18048.278;47877 B18048.261;47883 B18048.279;47892 B18048.262"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15891 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1960495) 67108864, degreeTerms% "15891 1;15892 -1;43714 -1;44726 -1;44732 -2;47103 -2;47126 -1;47709 -1;44758 -1;47123 -1;47133 -2;47710 -2;47720 -1;47846 -1;44775 -1;47204 -1;47209 -2;47801 -2;47822 -1;47876 -1;47227 -1;47820 -1;47828 -2;47877 -2;47883 -1;47892 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15892 B18048.280;43714 B18048.281;44726 B18048.239;44732 B18048.282;47103 B18048.240;44732 B18048.268;47103 B18048.241;47126 B18048.269;47709 B18048.242;44758 B18048.283;47123 B18048.243;47133 B18048.284;47710 B18048.244;47133 B18048.270;47710 B18048.245;47720 B18048.271;47846 B18048.246;44775 B18048.285;47204 B18048.255;47209 B18048.286;47801 B18048.256;47209 B18048.276;47801 B18048.257;47822 B18048.277;47876 B18048.258;47227 B18048.287;47820 B18048.259;47828 B18048.288;47877 B18048.290;47828 B18048.278;47877 B18048.261;47883 B18048.279;47892 B18048.262"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1960495) 67108864, degreeTerms% "15891 1;15892 -1;43714 -1;44726 -1;44732 -2;47103 -2;47126 -1;47709 -1;44758 -1;47123 -1;47133 -2;47710 -2;47720 -1;47846 -1;44775 -1;47204 -1;47209 -2;47801 -2;47822 -1;47876 -1;47227 -1;47820 -1;47828 -2;47877 -2;47883 -1;47892 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15896 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1632883) 67108864, degreeTerms% "15896 1;15901 -1;38108 -1;40866 -1;40872 -2;43492 -2;43499 -1;43637 -1;44718 -1;47102 -1;47111 -2;47710 -2;47717 -1;47847 -1;44727 -1;47104 -1;47124 -2;47711 -2;47719 -1;47848 -1;47196 -1;47800 -1;47808 -2;47877 -2;47882 -1;47893 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15901 B18048.289;38108 B18048.231;40866 B18048.232;40872 B18048.233;43492 B18048.234;40872 B18048.235;43492 B18048.236;43499 B18048.237;43637 B18048.238;44718 B18048.239;47102 B18048.240;47111 B18048.241;47710 B18048.298;47111 B18048.243;47710 B18048.299;47717 B18048.245;47847 B18048.246;44727 B18048.247;47104 B18048.248;47124 B18048.249;47711 B18048.300;47124 B18048.251;47711 B18048.301;47719 B18048.253;47848 B18048.254;47196 B18048.255;47800 B18048.256;47808 B18048.257;47877 B18048.258;47808 B18048.259;47877 B18048.260;47882 B18048.302;47893 B18048.262"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15896 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-32207) 1048576, degreeTerms% "15896 1;15900 -1;38111 -1;40866 -1;40879 -2;43492 -2;43504 -1;43637 -1;44729 -1;47102 -1;47130 -2;47710 -2;47724 -1;47847 -1;44733 -1;47104 -1;47134 -2;47711 -2;47725 -1;47848 -1;47206 -1;47800 -1;47825 -2;47877 -2;47886 -1;47893 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15900 B18048.289;38111 B18048.292;40866 B18048.232;40879 B18048.265;43492 B18048.234;40879 B18048.293;43492 B18048.236;43504 B18048.267;43637 B18048.238;44729 B18048.282;47102 B18048.240;47130 B18048.269;47710 B18048.298;47130 B18048.284;47710 B18048.299;47724 B18048.271;47847 B18048.246;44733 B18048.294;47104 B18048.248;47134 B18048.273;47711 B18048.300;47134 B18048.295;47711 B18048.301;47725 B18048.275;47848 B18048.254;47206 B18048.286;47800 B18048.256;47825 B18048.277;47877 B18048.258;47825 B18048.288;47877 B18048.260;47886 B18048.279;47893 B18048.262"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15896 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-547079) 16777216, degreeTerms% "15896 1;15899 -1;38125 -1;40872 -1;40879 -1;43492 -1;40895 -1;43499 -1;43504 -1;43637 -1;44750 -1;47111 -1;47130 -1;47710 -1;47153 -1;47717 -1;47724 -1;47847 -1;44759 -1;47124 -1;47134 -1;47711 -1;47160 -1;47719 -1;47725 -1;47848 -1;47221 -1;47808 -1;47825 -1;47877 -1;47840 -1;47882 -1;47886 -1;47893 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15899 B18048.263;38125 B18048.264;40872 B18048.233;40879 B18048.265;43492 B18048.234;40895 B18048.266;43499 B18048.237;43504 B18048.267;43637 B18048.238;44750 B18048.268;47111 B18048.241;47130 B18048.269;47710 B18048.298;47153 B18048.270;47717 B18048.245;47724 B18048.271;47847 B18048.246;44759 B18048.272;47124 B18048.249;47134 B18048.273;47711 B18048.300;47160 B18048.274;47719 B18048.253;47725 B18048.275;47848 B18048.254;47221 B18048.276;47808 B18048.257;47825 B18048.277;47877 B18048.258;47840 B18048.278;47882 B18048.302;47886 B18048.279;47893 B18048.262"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-547079) 16777216, degreeTerms% "15896 1;15899 -1;38125 -1;40872 -1;40879 -1;43492 -1;40895 -1;43499 -1;43504 -1;43637 -1;44750 -1;47111 -1;47130 -1;47710 -1;47153 -1;47717 -1;47724 -1;47847 -1;44759 -1;47124 -1;47134 -1;47711 -1;47160 -1;47719 -1;47725 -1;47848 -1;47221 -1;47808 -1;47825 -1;47877 -1;47840 -1;47882 -1;47886 -1;47893 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows18160
end
