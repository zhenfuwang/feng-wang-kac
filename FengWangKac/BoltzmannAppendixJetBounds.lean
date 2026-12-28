import FengWangKac.BoltzmannAppendixJetWindow

/-! # Successive uniform comparison with all parameter dependencies explicit -/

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

def jetStart (s L : ℝ) := max (4*s+1) ((L+L^2)/s) + 1

def slopeBudget (s L T M : ℝ) := jetCeiling (jetStart s L) (jetRate s M) T

def bendBudget (s L T M N : ℝ) := jetCeiling (slopeBudget s L T M) (jetRate s N) T

theorem jetStart_above (s L : ℝ) : 4*s+1 < jetStart s L :=
  lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one

theorem jetStart_initial (s L : ℝ) : (L+L^2)/s < jetStart s L :=
  lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one

theorem jetStart_pos (hs : 0 < s) (L : ℝ) : 0 < jetStart s L :=
  lt_trans (by positivity) (jetStart_above _ _)

theorem slopeBudget_lower (hs : 0 < s) (hm : 0 ≤ M) (ht : 0 ≤ T) (L : ℝ) :
    jetStart s L ≤ slopeBudget s L T M :=
  jetCeiling_lower (jetStart_pos hs L).le (jetRate_pos hs hm).le ht

theorem Orbit.uniform_slope (h : Orbit b γ u t s)
    (ht : t ≤ T) (hf : Datum (u 0) C' s L)
    (hb : ∀ r ∈ Icc (0:ℝ) t, TwoGaussians (u r) c C s A)
    (hm : 0 ≤ M) (he : ∀ r ∈ Icc (0:ℝ) t, SlopeBound b γ (u r) C s M)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) t) : SlopeCap (u r) C s (slopeBudget s L T M) := by
  have hs := h.parameter
  have hw (r) (hr : r ∈ Icc (0:ℝ) t) : Weight (u r) c C s A := ⟨hb _ hr,h.smooth hr⟩
  have hi := ((hw _ (left_mem_Icc.mpr h.time)).initial hf).1
  exact (h.slope_comparison hb hm (jetStart_above _ _) hi (jetStart_initial _ _) he hr).increase
    (hw _ hr) (jetCeiling_mono (jetStart_pos hs _).le (jetRate_pos hs hm).le (hr.2.trans ht))

theorem Orbit.uniform_window {N : ℝ} (h : Orbit b γ u t s) (hfold : b.Folded)
    (ht : t ≤ T) (hf : Datum (u 0) C' s L)
    (hb : ∀ r ∈ Icc (0:ℝ) t, TwoGaussians (u r) c C s A)
    (hm : 0 ≤ M) (hn : 0 ≤ N)
    (he : ∀ r ∈ Icc (0:ℝ) t, SlopeBound b γ (u r) C s M)
    (he' : ∀ r ∈ Icc (0:ℝ) t, SlopeCap (u r) C s (slopeBudget s L T M) →
      BendBound b γ (u r) C s N) :
    Window (full b γ) u t c C s A (jetCost c C s A (bendBudget s L T M N)) := by
  have hs := h.parameter
  have hT := h.time.trans ht
  have hw (r) (hr : r ∈ Icc (0:ℝ) t) : Weight (u r) c C s A := ⟨hb _ hr,h.smooth hr⟩
  have hi := ((hw _ (left_mem_Icc.mpr h.time)).initial hf).2
  have h₁ := slopeBudget_lower hs hm hT L
  have hk := (jetStart_pos hs L).le.trans h₁
  have h₂ := jetCeiling_lower hk (jetRate_pos hs hn).le hT
  have hg := h.uniform_slope ht hf hb hm he
  have hh (r : ℝ) := h.bend_comparison (t := r) hb hn ((jetStart_above _ _).trans_le h₁) hi
    ((jetStart_initial _ _).trans_le h₁) hg (fun r hr => he' _ hr (hg _ hr))
  refine h.window hfold hb (hk.trans h₂) fun r hr => ⟨(hg _ hr).increase (hw _ hr) h₂,?_⟩
  exact (hh r hr).increase (hw _ hr) (jetCeiling_mono hk (jetRate_pos hs hn).le (hr.2.trans ht))

end Regularized
end Appendix

end FengWangKac.Boltzmann
