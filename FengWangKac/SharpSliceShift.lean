import FengWangKac.SharpDataRate
import FengWangKac.KacWeakUniqueness
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Applying the classical local bound after a translation of time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff
namespace FengWangKac.Sharp

variable {l L G H T p M : ℝ}
variable {J K : ℝ} {f : Velocity → ℝ}
variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

theorem translated_rates (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) (hT : 0 ≤ T) :
    ∃ B > (0:ℝ), ∀ u, IsLandauSolution u →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      ∀ d, 0 < d → ClassicalData L J K (u d) → ∀ {n : ℕ}, 0 < n →
      ∃ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P ∧ P 0 = tensorDensity (u d) ∧
        LocalRates B T P (fun t => u (t+d)) := by
  obtain ⟨B,hB,hr⟩ := local_rate_of_data hL hJ hK hT
  refine ⟨B,hB,?_⟩
  intro u h hs hn d hd hi n hN
  obtain ⟨a,_,_,_,ha⟩ := hi.initial hL hJ hK
  obtain ⟨P,hP,h₀,_⟩ := ha.exists_unique_weak_kac hN
  let g := fun t => u (t+d)
  have he : g 0 = u d := by simp [g]
  have hg : ClassicalData L J K (g 0) := he.symm ▸ hi
  have h₀' : P 0 =ᵐ[volume] tensorDensity (g 0) := EventuallyEq.of_eq (by rw [he,h₀])
  refine ⟨P,hP,h₀,hr g hg (fun t ht => h.nonneg _ (add_nonneg ht hd.le)) ?_ ?_ ?_ ?_ hN P hP h₀'⟩
  · have hc : Continuous (fun z : ℝ × Velocity => (z.1+d,z.2)) := by fun_prop
    exact h.continuous.comp hc.continuousOn fun _ hz => ⟨add_nonneg hz.1 hd.le,hz.2⟩
  · have hc : ContDiff ℝ ∞ (fun z : ℝ × Velocity => (z.1+d,z.2)) := by fun_prop
    exact hs.comp hc.contDiffOn fun _ hz => ⟨add_pos hz.1 hd,hz.2⟩
  · intro R hR
    obtain ⟨C,hC⟩ := hn (R+d) (add_pos hR hd)
    exact ⟨C,fun t ht htR => hC _ (add_pos ht hd) (add_le_add_right htR _)⟩
  · intro t ht v
    exact (deriv_comp_add_const (fun s => u s v) d t).trans (h.equation _ (add_pos ht hd) v)

end FengWangKac.Sharp
