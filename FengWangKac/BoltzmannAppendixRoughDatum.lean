import FengWangKac.BoltzmannAppendixRoughLog
import FengWangKac.BoltzmannAppendixSecond
import FengWangKac.BoltzmannDecayGaussian

/-! # Weighted finite differences and angular representation before uniform estimates -/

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

theorem Orbit.rough (h : Orbit b γ u T s) :
    ∃ C L, ∀ t ∈ Icc (0:ℝ) T, Datum (u t) C s L := by
  obtain ⟨K,_,_,_,hk,_,_,_,hg⟩ := h.profile_bounds
  obtain ⟨M,hm,hM⟩ := h.relative
  have hs := h.parameter
  refine ⟨K,2*s+(M+M^2),fun t ht => ?_⟩
  obtain ⟨hf,hd⟩ := physical_log_bounds (h.smooth ht) (h.positive ht) hs (hM t ht)
  refine ⟨h.density ht,h.smooth ht,hk,hs,by positivity,fun v => ?_,fun v => ?_,fun v => ?_⟩
  · have hx := (le_abs_self _).trans ((hg t ht).1.cap.sup.bound v)
    exact (profile_equation s (u t) v).symm.trans_le
      ((mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans_eq (mul_comm _ _))
  · rw [add_mul]
    exact (hf v).trans (add_le_add
      (mul_le_mul_of_nonneg_left (norm_le_bracket v) (by positivity))
      ((le_add_of_nonneg_right (sq_nonneg _)).trans
        (le_mul_of_one_le_right (by positivity) (bracket_ge_one v))))
  exact (hd v).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (bracket_ge_one v)))

theorem Orbit.second (h : Orbit b γ u T s) :
    ∃ M, ∀ t ∈ Icc (0:ℝ) T, Second 8 (u t) M := by
  obtain ⟨C,L,hf⟩ := h.rough
  exact ⟨_,fun t ht => slice_second (hf t ht).slice 8⟩

theorem Orbit.collision (h : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T) :
    Q (full b γ) (u t) (u t) = Decay.collision (full b γ) (u t) (u t) := by
  rw [collision_self b γ (h.density ht)]
  exact funext fun v => (softQ_cutoff h.cutoff (h.density ht) (h.smooth ht).continuous γ v).symm

theorem Orbit.frame (h : Orbit b γ u T s) (hb : b.Folded)
    (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) :
    Integrable (Decay.angularDrift γ (u t) v) (angleMeasure b) ∧
      Q (full b γ) (u t) (u t) v =
        (1/2:ℝ)*∫ r, Decay.angularDrift γ (u t) v r ∂angleMeasure b := by
  obtain ⟨M,hf⟩ := h.second
  rw [h.collision ht]
  exact (hf t ht).frame (k := 4) hb h.soft (by decide) v

theorem Orbit.background (h : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T)
    (hB : ∀ v, u t v ≤ B) : Background (u t) B :=
  ⟨(h.smooth ht).continuous,fun v => (h.positive ht v).le,hB,
    (h.density ht).integrable,(h.density ht).mass.le⟩

end Regularized
end Appendix

end FengWangKac.Boltzmann
