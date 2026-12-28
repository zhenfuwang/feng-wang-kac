import FengWangKac.BoltzmannAppendixClassical

/-! # Excluding early contact by comparison with a bounded classical solution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

theorem restrict_solution (hu : LogSolution b γ u T c C a A L) (ht : t ∈ Icc 0 T) :
    LogSolution b γ u t c C a A L := by
  refine ⟨ht.1,fun _ hr => hu.slice _ ⟨hr.1,hr.2.trans ht.2⟩,fun v => ?_,
    fun v r hr => hu.equation v r ⟨hr.1,hr.2.trans ht.2⟩⟩
  exact (hu.integrable v).mono_set (by
    rw [uIcc_of_le ht.1,uIcc_of_le hu.time]
    exact Icc_subset_Icc_right ht.2)

theorem solution_congr (hu : LogSolution b γ u T c C a A L)
    (he : EqOn u q (Icc 0 T)) : LogSolution b γ q T c C a A L := by
  refine ⟨hu.time,fun t ht => ?_,fun v => ?_,fun v t ht => ?_⟩
  · rw [← he ht]
    exact hu.slice t ht
  · apply (hu.integrable v).congr
    rw [uIoc_of_le hu.time]
    intro t ht
    simp only [he (Ioc_subset_Icc_self ht)]
  rw [← he ht,← he (left_mem_Icc.mpr hu.time),hu.equation v _ ht]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro r hr
  simp only [he (show r ∈ Icc 0 T from ⟨hr.1,hr.2.trans ht.2⟩)]

/-- A velocity attaining the maximum need not survive extraction of a subsequence. -/
def Reaches (f : Velocity → ℝ) (B : ℝ) := ∀ ε > 0, ∃ v, B ≤ f v + ε

theorem no_contact (hb : U < B) (hu : ∀ v, f v ≤ U) : ¬ Reaches f B := by
  intro h
  obtain ⟨v,hv⟩ := h ((B-U)/2) (half_pos (sub_pos.mpr hb))
  linarith [hu v]

theorem Classical.no_stop (hu : Classical b γ u T) (hq : LogSolution b γ q t c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (he : u 0 = q 0) (ht : t ≤ T)
    (huB : ∀ r ∈ Icc 0 T, ∀ v, u r v ≤ U) (hB : U < B)
    (hc : t < T → Reaches (q t) B) :
    t = T ∧ LogSolution b γ u T c C a A L := by
  have eq := hu.compare hq hb hγ he ht
  have h : t = T := ht.eq_or_lt.resolve_right fun hl => by
    have hq' := hc hl
    rw [← eq (right_mem_Icc.mpr hq.time)] at hq'
    exact no_contact hB (huB t ⟨hq.time,ht⟩) hq'
  exact ⟨h,h ▸ solution_congr hq eq.symm⟩

end Appendix

end FengWangKac.Boltzmann
