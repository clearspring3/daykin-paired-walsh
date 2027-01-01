import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Daykin

/-- Pairwise slack for two Walsh coefficients separated by a singleton. -/
def loss (a m x y : ℝ) :=
  a * (m * (x^2 + y^2) + x^3 + y^3) - (a+m)*x*y*(m+x+y)

theorem pair (a m x y : ℝ) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hx : -m ≤ x) (hy : -m ≤ y) (hs : x+y ≤ a-m) : 0 ≤ loss a m x y := by
  have base : 0 ≤ a * (m * (x^2+y^2) + x^3+y^3) := by
    apply mul_nonneg ha
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ m+x by linarith),
      mul_nonneg (sq_nonneg y) (show 0 ≤ m+y by linarith)]
  by_cases h : 0 ≤ x*y*(m+x+y)
  · by_cases hxy : 0 ≤ x*y
    · by_cases hsum : 0 ≤ m+x+y
      · unfold loss
        have h1 := mul_nonneg (mul_nonneg ha hsum) (sq_nonneg (x-y))
        have h2 := mul_nonneg (mul_nonneg hm hxy) (show 0 ≤ a-m-x-y by linarith)
        linarith only [h1,h2]
      · have he := mul_nonpos_of_nonneg_of_nonpos hxy (le_of_not_ge hsum)
        unfold loss
        linarith only [base, mul_nonpos_of_nonneg_of_nonpos (add_nonneg ha hm) he]
    · have hs' : 0 ≤ m+x+y := by
        by_contra hn
        exact hxy (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      unfold loss
      linarith only [base, mul_nonpos_of_nonneg_of_nonpos (add_nonneg ha hm)
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hxy) hs')]
  · unfold loss
    linarith only [base,mul_nonpos_of_nonneg_of_nonpos (add_nonneg ha hm) (le_of_not_ge h)]


/-- Optimize the bound by factoring the residual over the reals. -/
theorem scalar (a m : ℝ) (ha : 0 < a) (hm : 0 ≤ m) (hma : m ≤ a)
    (h : a^2*(a+m)^2 ≤ a^2*m+(a+m)*m^2/2) :
    (a-m)/2 ≤ 2*Real.sqrt 2 - 11/4 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hr : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hp : 0 ≤ (m-(Real.sqrt 2-1)*a)^2 *
      (m^2+2*(Real.sqrt 2-1)*m*a+(2*Real.sqrt 2-1)*a^2) := by
    have h1 : 0 ≤ Real.sqrt 2-1 := by linarith
    have h2 : 0 ≤ 2*Real.sqrt 2-1 := by linarith
    positivity
  have hf : (a-m)*(2*a^2*m+(a+m)*m^2) ≤
      4*(2*Real.sqrt 2-11/4)*a^2*(a+m)^2 := by
    apply sub_nonneg.mp
    convert hp using 1
    have hs3 : Real.sqrt 2 ^ 3 = 2*Real.sqrt 2 := by rw [pow_succ,hs]
    ring_nf
    simp only [hs3,hs]
    ring
  apply le_of_mul_le_mul_right _ (show 0 < 4*a^2*(a+m)^2 by positivity)
  linarith only [hf,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hma)]

/-- Abstract paired moment bound. The distinguished pair is excluded from positivity. -/
theorem bound {ι : Type} [Fintype ι] (D : Finset ι) (o : ι) (ho : o ∈ D) (x y : ι → ℝ) (a m : ℝ)
    (ha : 0 < a) (hm : 0 ≤ m) (hma : m ≤ a)
    (xo : x o = a) (yo : y o = -m)
    (hxy : ∀ i ∈ D, i ≠ o → -m ≤ x i ∧ -m ≤ y i ∧ x i + y i ≤ a-m)
    (h2 : ∑ i ∈ D, (x i ^2 + y i ^2) = a)
    (h3 : ∑ i ∈ D, (x i ^3 + y i ^3) = 0)
    (hs2 : ∑ i ∈ D, (x i + y i)^2 = a-m)
    (hs3 : ∑ i ∈ D, (x i + y i)^3 = 0) :
    (a-m)/2 ≤ 2*Real.sqrt 2 - 11/4 := by
  classical
  apply scalar a m ha hm hma
  have h0 : loss a m (x o) (y o) ≤ ∑ i ∈ D, loss a m (x i) (y i) := by
    rw [← Finset.add_sum_erase _ _ (ho)]
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro i hi
    obtain ⟨hx,hy,hs⟩ := hxy i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1
    exact pair a m _ _ ha.le hm hx hy hs
  have he : ∀ u v : ℝ, loss a m u v =
      (a*m+(a+m)*m/2)*(u^2+v^2)+(a+(a+m)/3)*(u^3+v^3)
      - ((a+m)*m/2)*(u+v)^2-((a+m)/3)*(u+v)^3 := by intros; unfold loss; ring
  rw [xo,yo] at h0
  simp_rw [he] at h0
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h2,h3,hs2,hs3] at h0
  linarith only [h0]
end Daykin
end

noncomputable section
namespace Daykin
open Finset
variable {I : Type} [DecidableEq I]
abbrev Cube (I : Type) := Finset I
def flipAt (i : I) (s : Cube I) := if i ∈ s then s.erase i else insert i s
@[simp] lemma flip_flip (i : I) (s : Cube I) : flipAt i (flipAt i s) = s := by
  by_cases h : i ∈ s <;> simp [flipAt,h]
def ch (s A : Cube I) : ℝ := ∏ i ∈ s, if i ∈ A then (-1:ℝ) else 1
lemma ch_flip (i : I) (s A : Cube I) :
    ch (flipAt i s) A = (if i ∈ A then (-1:ℝ) else 1)*ch s A := by
  by_cases h : i ∈ s
  · unfold ch
    rw [flipAt,ite_eq_left h, ← mul_prod_erase _ _ h]
    split <;> ring
  · simp only [flipAt,ite_eq_right h,ch,prod_insert h]
lemma ch_symm (s A : Cube I) : ch s A = ch A s := by
  have he (a b : Cube I) : ch a b = (-1:ℝ)^(a ∩ b).card := by
    rw [ch,← prod_filter,show a.filter (fun i => i ∈ b) = a ∩ b by ext; simp,prod_const]
  rw [he,he,inter_comm]
lemma ch_abs (s A : Cube I) : |ch s A| = 1 := by
  unfold ch
  rw [Finset.abs_prod]
  apply prod_eq_one
  intro i _
  split <;> simp
def size (I : Type) [Fintype I] : ℝ := Fintype.card (Cube I)
lemma size_pos (I : Type) [Fintype I] : 0 < size I := by unfold size; positivity
variable [Fintype I]
lemma cancel (i : I) (f : Cube I → ℝ) (h : ∀ s, f (flipAt i s) = -f s) :
    ∑ s, f s = 0 := by
  let e : Equiv.Perm (Cube I) := ⟨flipAt i,flipAt i,flip_flip i,flip_flip i⟩
  have he : ∑ s, f (flipAt i s) = ∑ s, f s := Equiv.sum_comp e f
  simp_rw [h,sum_neg_distrib] at he
  linarith
lemma ortho (A B : Cube I) :
    ∑ s, ch s A * ch s B = if A = B then size I else 0 := by
  split
  next h =>
    subst B
    have he (s : Cube I) : ch s A * ch s A = 1 := by
      rw [← sq,← sq_abs,ch_abs,one_pow]
    simp [he,size]
  next h =>
    have hd : ∃ i, ¬(i ∈ A ↔ i ∈ B) := by
      by_contra! hf
      exact h (Finset.ext hf)
    obtain ⟨i,hi⟩ := hd
    apply cancel i
    intro s
    rw [ch_flip,ch_flip]
    split <;> split <;> first | ring1 | tauto
lemma triple (A B C : Cube I) (i : I) (ha : i ∈ A) (hb : i ∈ B) (hc : i ∈ C) :
    ∑ s, ch s A * ch s B * ch s C = 0 := by
  apply cancel i
  intro s
  simp [ch_flip,ha,hb,hc]
end Daykin
end

noncomputable section
namespace Daykin
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Fam (I : Type) := Finset (Cube I)
def dense (F : Fam I) : ℝ := (F.card:ℝ) / size I
def coef (F : Fam I) (s : Cube I) : ℝ := (∑ A ∈ F, ch s A) / size I
def intersecting (F : Fam I) := ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∃ i, i ∈ A ∧ i ∈ B ∧ i ∈ C
@[simp] lemma coef_zero (F : Fam I) : coef F ∅ = dense F := by simp [coef,ch,dense]
lemma second (F : Fam I) : ∑ s, coef F s ^2 = dense F := by
  unfold coef dense
  simp_rw [div_pow,← sum_div,sq,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  have h (A : Cube I) (ha : A ∈ F) :
      (∑ s, ∑ B ∈ F, ch s A * ch s B) = size I := by
    rw [sum_comm]
    simp [ortho,ha]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
  have hp := (size_pos I).ne'
  field_simp
lemma third (F : Fam I) (hf : intersecting F) : ∑ s, coef F s ^3 = 0 := by
  unfold coef
  simp_rw [div_pow,← sum_div, pow_succ _ 2,sq,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro A ha
  rw [sum_comm]
  apply sum_eq_zero
  intro B hb
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro C hc
  obtain ⟨i,h1,h2,h3⟩ := hf A ha B hb C hc
  exact triple A C B i h1 h3 h2
end Daykin
end

noncomputable section
namespace Daykin
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
def avoid (F : Fam I) (i : I) := F.filter (fun A => i ∉ A)
def half (i : I) : Fam I := avoid univ i
lemma half_sum (i : I) (f : Cube I → ℝ) :
    ∑ s ∈ half i, (f s + f (flipAt i s)) = ∑ s, f s := by
  let e : Equiv.Perm (Cube I) := ⟨flipAt i,flipAt i,flip_flip i,flip_flip i⟩
  have he : (∑ s, if i ∉ s then f (flipAt i s) else 0) =
      ∑ s, if i ∈ s then f s else 0 := by
    rw [← Equiv.sum_comp e (fun s => if i ∈ s then f s else (0:ℝ))]
    apply sum_congr rfl
    intro s _
    change _ = if i ∈ flipAt i s then f (flipAt i s) else 0
    by_cases h : i ∈ s <;> simp [flipAt,h]
  rw [half,avoid,sum_add_distrib,sum_filter,sum_filter,he,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases h : i ∈ s <;> simp [h]
lemma section_coef (F : Fam I) (i : I) (s : Cube I) :
    coef F s + coef F (flipAt i s) = 2*coef (avoid F i) s := by
  unfold coef avoid
  rw [← add_div,← mul_div_assoc,← sum_add_distrib,sum_filter,mul_sum]
  congr 1
  apply sum_congr rfl
  intro A _
  rw [ch_flip]
  by_cases h : i ∈ A <;> simp [h]; ring
lemma coef_bound (F : Fam I) (s : Cube I) : |coef F s| ≤ dense F := by
  rw [coef,dense,abs_div,abs_of_pos (size_pos I)]
  apply div_le_div_of_nonneg_right _ (size_pos I).le
  exact (abs_sum_le_sum_abs _ _).trans (by simp [ch_abs])
end Daykin
end

noncomputable section
namespace Daykin
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
def up (F : Fam I) := ∀ A ∈ F, ∀ i : I, insert i A ∈ F
lemma fullsum (F : Fam I) (s : Cube I) :
    coef F s = (∑ A : Cube I, if A ∈ F then ch s A else 0) / size I := by
  rw [coef,← sum_filter]
  simp
lemma low (F : Fam I) (hu : up F) (s : Cube I) (i : I) (hi : i ∈ s) :
    coef F {i} ≤ coef F s := by
  rw [fullsum,fullsum,← half_sum i,← half_sum i (fun A => if A ∈ F then ch s A else 0)]
  apply div_le_div_of_nonneg_right _ (size_pos I).le
  apply sum_le_sum
  intro A hA
  have hn := (mem_filter.mp hA).2
  have hz : ch s (flipAt i A) = -ch s A := by
    rw [ch_symm,ch_flip,ite_eq_left hi,ch_symm A]
    ring
  have h0 : ch {i} A = 1 := by simp [ch,hn]
  have h1 : ch {i} (flipAt i A) = -1 := by simp [ch,flipAt,hn]
  rw [hz,h0,h1]
  by_cases h : A ∈ F
  · have ht : flipAt i A ∈ F := by simpa [flipAt,hn] using hu A h i
    simp [h,ht]
  · by_cases ht : flipAt i A ∈ F
    · simp [h,ht]
      exact (abs_le.mp (ch_abs s A).le).2
    · simp [h,ht]
lemma singleton (F : Fam I) (i : I) :
    dense F + coef F {i} = 2*dense (avoid F i) := by
  simpa [flipAt] using section_coef F i ∅
end Daykin
end

noncomputable section
namespace Daykin
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
lemma sec_moment (F : Fam I) (i : I) (k : ℕ) :
    2 * (∑ s ∈ half i, (coef F s + coef F (flipAt i s))^k) =
      2^k * ∑ s, coef (avoid F i) s ^k := by
  rw [← half_sum i (fun s => coef (avoid F i) s ^k),mul_sum,mul_sum]
  apply sum_congr rfl
  intro s _
  have h := section_coef F i (flipAt i s)
  rw [flip_flip,add_comm] at h
  have he : coef (avoid F i) s = coef (avoid F i) (flipAt i s) := by
    linarith only [h,section_coef F i s]
  rw [section_coef,mul_pow,← he]
  ring

lemma up_bound [Nonempty I] (F : Fam I) (hne : F.Nonempty)
    (hu : up F) (hf : intersecting F) :
    ∃ i : I, dense (avoid F i) ≤ 2*Real.sqrt 2 - 11/4 := by
  obtain ⟨i,_,hi⟩ := exists_min_image (univ : Finset I) (fun j => coef F {j}) univ_nonempty
  have ha : 0 < dense F := div_pos (by exact_mod_cast card_pos.mpr hne) (size_pos I)
  have hm : 0 ≤ -coef F {i} := by
    rw [fullsum,← half_sum i,neg_nonneg]
    apply div_nonpos_of_nonpos_of_nonneg _ (size_pos I).le
    apply sum_nonpos
    intro A hA
    have hn := (mem_filter.mp hA).2
    by_cases h : A ∈ F
    · simp [h,hu A h i,ch,flipAt,hn]
    · simp [h,ch,flipAt,hn]
      split <;> norm_num
  have hma : -coef F {i} ≤ dense F := by linarith [(abs_le.mp (coef_bound F {i})).1]
  have hlo (s : Cube I) (hs : s ≠ ∅) : coef F {i} ≤ coef F s := by
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs
    exact (hi j (mem_univ _)).trans (low F hu s j hj)
  have hsec : intersecting (avoid F i) := by
    intro A ha' B hb C hc
    exact hf A (mem_filter.mp ha').1 B (mem_filter.mp hb).1 C (mem_filter.mp hc).1
  refine ⟨i,?_⟩
  have he : dense (avoid F i) = (dense F - -coef F {i})/2 := by linarith [singleton F i]
  rw [he]
  apply bound (half i) ∅ (by simp [half,avoid]) (coef F) (fun s => coef F (flipAt i s))
    _ _ ha hm hma (coef_zero F) (by simp [flipAt])
  · intro s hs hne'
    have hn := (mem_filter.mp hs).2
    refine ⟨by simpa using hlo s hne', by simpa using hlo (flipAt i s) (by simp [flipAt,hn]), ?_⟩
    rw [section_coef]
    linarith [le_trans (le_abs_self _) (coef_bound (avoid F i) s)]
  · exact (half_sum i (fun s => coef F s ^2)).trans (second F)
  · exact (half_sum i (fun s => coef F s ^3)).trans (third F hf)
  · linarith [sec_moment F i 2,second (avoid F i)]
  · linarith [sec_moment F i 3,third _ hsec]
end Daykin
end

noncomputable section
namespace Daykin
open Finset
/-- A minimum degree bound for three-wise union families, allowing repetitions. -/
theorem three_union {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (F : Finset (Finset I))
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ∪ B ∪ C ≠ univ) :
    ∃ i : I, ((F.filter (fun A => i ∈ A)).card : ℝ) ≤
      (2 * Real.sqrt 2 - 11/4) * 2^(Fintype.card I) := by
  classical
  by_cases hn : F.Nonempty
  · let G : Fam I := univ.filter (fun S => ∃ A ∈ F, Aᶜ ⊆ S)
    have gne : G.Nonempty := by
      obtain ⟨A,ha⟩ := hn
      exact ⟨Aᶜ,mem_filter.mpr ⟨mem_univ _,A,ha,Subset.rfl⟩⟩
    have gu : up G := by
      intro S hs i
      obtain ⟨A,ha,hsub⟩ := (mem_filter.mp hs).2
      exact mem_filter.mpr ⟨mem_univ _,A,ha,Subset.trans hsub (subset_insert i S)⟩
    have gi : intersecting G := by
      intro S hs T ht U hu
      obtain ⟨A,ha,hA⟩ := (mem_filter.mp hs).2
      obtain ⟨B,hb,hB⟩ := (mem_filter.mp ht).2
      obtain ⟨C,hc,hC⟩ := (mem_filter.mp hu).2
      have he : ∃ i, i ∉ A ∪ B ∪ C := by
        by_contra! hall
        exact h A ha B hb C hc (eq_univ_of_forall hall)
      obtain ⟨i,hi⟩ := he
      simp only [mem_union,not_or] at hi
      exact ⟨i,hA (mem_compl.mpr hi.1.1),hB (mem_compl.mpr hi.1.2),hC (mem_compl.mpr hi.2)⟩
    obtain ⟨i,hi⟩ := up_bound G gne gu gi
    refine ⟨i,?_⟩
    have hcard : (F.filter (fun A => i ∈ A)).card ≤ (avoid G i).card := by
      apply card_le_card_of_injOn (fun A => Aᶜ)
      · intro A hA
        obtain ⟨ha,hia⟩ := mem_filter.mp hA
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,A,ha,Subset.rfl⟩,by simpa⟩
      · intro A _ B _ he
        simpa using congrArg (fun S : Finset I => Sᶜ) he
    have hs : size I = 2^(Fintype.card I) := by simp [size,Cube]
    have hh := (div_le_iff₀ (size_pos I)).mp hi
    rw [hs] at hh
    exact le_trans (by exact_mod_cast hcard) hh
  · rw [not_nonempty_iff_eq_empty.mp hn]
    refine ⟨Classical.arbitrary I,?_⟩
    have h0 : 0 ≤ 2*Real.sqrt 2 - 11/4 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
    simp only [filter_empty, card_empty,Nat.cast_zero]
    positivity

#print axioms three_union
end Daykin
end


theorem Daykin.strict_improvement :
    2 * Real.sqrt 2 - 11/4 < 63/736 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

#print axioms Daykin.strict_improvement
