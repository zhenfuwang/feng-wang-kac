import FengWangKac.BoltzmannCrossYoung

/-! # An entropy bound for every cut under the correlated law -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}
variable {ν : Measure (Fin n → α)} [IsProbabilityMeasure ν]
variable {U V W : (Fin n → α) → ℝ} {I : Finset (Fin n)}
variable {T R L K : ℝ}
open InformationTheory

def splitCost (p A D : ℝ) :=
  (2+A^2) + 3*(A+A^2) + tailConstant p + linearCost A D

omit [IsProbabilityMeasure μ] in
theorem MultKernel.split_region (h : MultKernel μ g p A H) (hn : 0 < n) (hT : 0 < T)
    (ht : T^2 ≤ n) (hb : n*tailMean T p A ^ 2 = A^2)
    (I : Finset (Fin n)) (x : Fin n → α) :
    (n:ℝ)⁻¹ * |splitSum (crossPair H g T) I x| ≤
    2 + A^2 + 3*massCost g T x + rareCost g T A x +
      (region g T A Iᶜ).indicator (crossScore μ H g T I) x := by
  by_cases hx : x ∈ region g T A Iᶜ
  · rw [Set.indicator_of_mem hx]
    exact (h.split_bound hn hT hb I x).trans
      (add_le_add (le_add_of_nonneg_right (rareCost_nonneg _ _ _ _)) le_rfl)
  have hf : x ∉ region g T A univ := fun hx' => hx ((low_le_full g T Iᶜ x).trans hx')
  rw [Set.indicator_of_notMem hx,add_zero,rareCost,Set.indicator_of_mem (Set.mem_compl hf),mul_one]
  have hh := h.mass_range T I x
  have hv := cross_bias hn hh.1 hh.2 (h.cross_coarse hT I x)
  change _ ≤ n*T^2 + massCost g T x at hv
  linarith only [hv,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n),
    massCost_nonneg g T x,sq_nonneg A]

theorem MultKernel.split_cost (h : MultKernel μ g p A H) (hn : 0 < n)
    (hk : klDiv ν (law μ n) ≠ ∞) (hj : Joint ν g p A) (I : Finset (Fin n)) :
    Expected ν (fun x => (n:ℝ)⁻¹ * |splitSum (crossPair H g (powerLevel n p)) I x|)
      (splitCost p A (klDiv ν (law μ n)).toReal) := by
  let T := powerLevel n p
  have hT := powerLevel_pos hn p
  obtain ⟨_,hb,he⟩ := tailMean_level h.power (zero_lt_one.trans_le h.bound_one) hn
  have hl := (h.cross_linear hT hb I).entropy h.toPowerWeight hn hk
  have hr := hj.rare_cost h.toPowerWeight hn
  have hu := (hj.mass_cost h.toPowerWeight hn).scale (by norm_num : (0:ℝ) ≤ 3)
  have hm : Measurable (fun x => (n:ℝ)⁻¹ * |splitSum (crossPair H g T) I x|) := by
    have := h.cross_meas T
    unfold splitSum
    fun_prop
  exact ((((Expected.const ν (2+A^2)).add hu).add hr).add hl).mono hm (fun _ => by positivity)
    (h.split_region hn hT (powerLevel_le h.power hn) he I)

end FengWangKac.Boltzmann.Sums
