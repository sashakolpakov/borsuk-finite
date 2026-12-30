module

public import FiniteBorsuk.BicliqueVarietyBlock

/-! An explicit rational graph chart for each Wᵣ. We prove both inverse
laws on representatives, with the second law taken up to the independent
column scalings. -/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Biclique.Variety

variable {K : Type*} [Field K] {m n r d : ℕ}

structure Plan (K : Type*) [Field K] (r d : ℕ) where
  F : Split K r d
  B : Block r
  D : Block d
  size : r+d = 9

namespace Plan

theorem exists_plan (K : Type*) [Field K] (hr : 1 ≤ r) (hr' : r ≤ 8) :
    Nonempty (Plan K r (9-r)) := by
  obtain ⟨S⟩ := Split.exists_of_sum (r:=r) (d:=9-r) K (by omega)
  obtain ⟨B⟩ := Block.exists_block hr (by omega)
  obtain ⟨D⟩ := Block.exists_block (r:=9-r) (by omega) (by omega)
  exact ⟨S,B,D,by omega⟩

variable (T : Plan K r d)

abbrev Slot := (Fin d × Fin r) ⊕ T.B.Off ⊕ T.D.Off
abbrev Param := T.Slot → K

theorem slot_count : Fintype.card T.Slot = 70 + r*(9-r) := by
  have hr : 0 < r := Nat.zero_lt_of_lt (T.B.lead 0).isLt
  have hd : 0 < d := Nat.zero_lt_of_lt (T.D.lead 0).isLt
  have hs := T.size
  unfold Slot
  rw [Fintype.card_sum,Fintype.card_sum,T.B.card_off,T.D.card_off,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    show 9-r = d by omega, Nat.mul_comm d r]
  omega

def A (w : T.Param) : Mat K d r := Matrix.of fun i j => w (.inl (i,j))
def x (w : T.Param) := T.B.pack (fun i => w (.inr (.inl i)))
def y (w : T.Param) := T.D.pack (fun i => w (.inr (.inr i)))

def build (w : T.Param) : Point K :=
  (T.F.graph (T.A w) * T.x w,T.F.dual (T.A w) * T.y w)

def first (p : Point K) := T.F.Uᵀ * p.1
def last (p : Point K) := T.F.Vᵀ * p.2

theorem first_build (w : T.Param) : T.first (T.build w) = T.x w := by
  change T.F.Uᵀ * (T.F.graph _ * T.x w) = _
  rw [← Matrix.mul_assoc,T.F.head_graph,Matrix.one_mul]

theorem last_build (w : T.Param) : T.last (T.build w) = T.y w := by
  change T.F.Vᵀ * (T.F.dual _ * T.y w) = _
  rw [← Matrix.mul_assoc,T.F.tail_dual,Matrix.one_mul]

def read (p : Point K) : T.Param :=
  Sum.elim (fun i => T.F.slope p.1 (T.B.E (K:=K)) i.1 i.2)
    (Sum.elim (T.B.unpack (T.first p)) (T.D.unpack (T.last p)))

def domain : Set T.Param := {w | T.B.Good (T.x w) ∧ T.D.Good (T.y w)}
def locus : Set (Point K) :=
  {p | p ∈ W K r ∧ T.B.Good (T.first p) ∧ T.D.Good (T.last p)}

theorem zero_mem : (0 : T.Param) ∈ T.domain := by
  have h (a : ℕ) (B : Block a) : B.Good (B.pack (0 : B.Off → K)) :=
    ⟨by rw [Block.pack_zero,det_one]; exact one_ne_zero, fun j => by simp⟩
  exact ⟨h _ T.B,h _ T.D⟩

theorem locus_saturated : Saturated T.locus := by
  intro p q hp h
  refine ⟨w_saturated hp.1 h, ?_⟩
  obtain ⟨u,v,hu,hv,hx,hy⟩ := h
  rw [first,last,hx,hy,← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact ⟨T.B.good_scale hu hp.2.1,T.D.good_scale hv hp.2.2⟩

theorem build_valid (w : T.Param) : Valid (T.build w) := by
  have hl {k : ℕ} (M : Mat K k 9) (X : Cols K) (B : Block k)
      (h : ∀ j, (M * X) (B.lead j) j = 1) : ∀ j, X.col j ≠ 0 := by
    intro j hn
    have he (i) : X i j = 0 := congrFun hn i
    have := h j
    simp [Matrix.mul_apply,he] at this
  exact ⟨hl T.F.Uᵀ _ T.B (fun j => by change T.first (T.build w) _ _ = _; rw [T.first_build]; exact T.B.lead_pack ..),
    hl T.F.Vᵀ _ T.D (fun j => by change T.last (T.build w) _ _ = _; rw [T.last_build]; exact T.D.lead_pack ..)⟩

theorem build_mem (w : T.Param) : T.build w ∈ W K r := by
  have hs := T.size
  have hd : d = 9-r := by omega
  refine ⟨⟨T.build_valid w, ?_⟩,
    (rank_mul_le_left _ _).trans (rank_le_width (T.F.graph (T.A w))),
    (rank_mul_le_left _ _).trans ((rank_le_width (T.F.dual (T.A w))).trans hd.le)⟩
  simp only [build,transpose_mul]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (T.F.graph (T.A w))ᵀ,
    T.F.incident_frames,Matrix.zero_mul,Matrix.mul_zero]

theorem maps {w : T.Param} (h : w ∈ T.domain) : T.build w ∈ T.locus :=
  ⟨T.build_mem w,by rw [T.first_build]; exact h.1,by rw [T.last_build]; exact h.2⟩

theorem pivot_nonzero {p : Point K} (h : p ∈ T.locus) :
    (T.F.pivot p.1 (T.B.E (K := K))).det ≠ 0 := by
  rw [Split.pivot,← Matrix.mul_assoc]
  exact h.2.1.1

theorem read_build {w : T.Param} (h : w ∈ T.domain) : T.read (T.build w) = w := by
  have he : T.F.graph (T.A w) * (T.first (T.build w)) = (T.build w).1 := by
    rw [T.first_build]; rfl
  have ha := T.F.slope_unique (T.pivot_nonzero (T.maps h)) he
  funext i
  rcases i with ij | (i|j)
  · exact congrArg (fun M => M ij.1 ij.2) ha
  · simp only [read,Sum.elim_inr,Sum.elim_inl,T.first_build,x,Block.unpack_pack]
  · simp only [read,Sum.elim_inr,Sum.elim_inr,T.last_build,y,Block.unpack_pack]

theorem read_mem {p : Point K} (h : p ∈ T.locus) : T.read p ∈ T.domain := by
  change T.B.Good (T.B.pack (T.B.unpack (T.first p))) ∧
    T.D.Good (T.D.pack (T.D.unpack (T.last p)))
  rw [T.B.pack_unpack h.2.1,T.D.pack_unpack h.2.2]
  exact ⟨T.B.good_scale (fun j => inv_ne_zero (h.2.1.2 j)) h.2.1,
    T.D.good_scale (fun j => inv_ne_zero (h.2.2.2 j)) h.2.2⟩

theorem build_read {p : Point K} (h : p ∈ T.locus) : Same p (T.build (T.read p)) := by
  have he := T.F.recover h.1 (T.pivot_nonzero h)
  refine ⟨_,_,fun j => inv_ne_zero (h.2.1.2 j),fun j => inv_ne_zero (h.2.2.2 j),?_,?_⟩
  · change T.F.graph (T.F.slope p.1 _) * T.B.pack (T.B.unpack (T.first p)) = _
    rw [T.B.pack_unpack h.2.1,← Matrix.mul_assoc,first,he.1]
  · change T.F.dual (T.F.slope p.1 _) * T.D.pack (T.D.unpack (T.last p)) = _
    rw [T.D.pack_unpack h.2.2,← Matrix.mul_assoc,last,he.2]

end Plan
end Biclique.Variety
