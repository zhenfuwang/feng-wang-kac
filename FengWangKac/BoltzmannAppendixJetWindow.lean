import FengWangKac.BoltzmannAppendixBendContact

/-! # From weighted operator bounds to a classical logarithmic window -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

def jetCost (c C s A K : ℝ) :=
  max (√(K * heightCost c C s A)) (2*K * heightCost c C s A)

theorem Weight.control (h : Weight f c C s A) (hk : 0 ≤ K)
    (hg : SlopeCap f C s K) (ht : BendCap f C s K) :
    LogControl f (jetCost c C s A K) := by
  have he (v) : K * height C s f v ≤ K * heightCost c C s A * bracket v ^ 2 :=
    (mul_le_mul_of_nonneg_left (h.upper v) hk).trans_eq (mul_assoc _ _ _).symm
  refine LogControl.of_second ((sqrt_nonneg _).trans (le_max_left _ _)) h.log ?_ ?_
  · intro v
    rw [← h.score]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (bracket_pos v).le)
    have hx := h.cost
    have hy := bracket_pos v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    exact (hg v).trans (he v)
  intro v
  refine (h.score_bound v).trans ((add_le_add (ht v) (hg v)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  linarith only [he v]

theorem Orbit.path (h : Orbit b γ u T s) : ∃ M, Path b γ u T M := by
  obtain ⟨M,hm⟩ := h.second
  refine ⟨M,h.time,hm,fun t ht v => (h.positive ht v).le,fun v => ?_,fun v t ht => ?_⟩
  · exact fun _ ht => (h.derivative ht v).continuousWithinAt
  exact (h.derivative (Ioo_subset_Icc_self ht) v).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem Orbit.window (h : Orbit b γ u T s) (hb : b.Folded)
    (hh : ∀ t ∈ Icc (0:ℝ) T, TwoGaussians (u t) c C s A)
    (hk : 0 ≤ K) (he : ∀ t ∈ Icc (0:ℝ) T, SlopeCap (u t) C s K ∧ BendCap (u t) C s K) :
    Window (full b γ) u T c C s A (jetCost c C s A K) := by
  obtain ⟨M,hp⟩ := h.path
  have hi (v : Velocity) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
      IntervalIntegrable (fun r => Decay.collision (full b γ) (u r) (u r) v) volume 0 t := by
    have hj := hp.interval hb h.soft v t
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hj ⊢
    refine hj.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := t))]
      with r hr
    simp only [Appendix.rhs,freeze_eq u (show r ∈ Icc (0:ℝ) T from ⟨hr.1.le,hr.2.trans ht.2⟩)]
  refine ⟨h.time,fun t ht => ?_,fun v => hi v T (right_mem_Icc.mpr h.time),fun v t ht => ?_⟩
  · have hw : Weight (u t) c C s A := ⟨hh _ ht,h.smooth ht⟩
    exact ⟨h.density ht,hh _ ht,hw.control hk (he _ ht).1 (he _ ht).2⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((hp.continuous v).mono (Icc_subset_Icc_right ht.2))
    (fun r hr => hp.equation v r ⟨hr.1,hr.2.trans_le ht.2⟩) (hi v t ht)]
  ring

end Regularized
end Appendix

end FengWangKac.Boltzmann
