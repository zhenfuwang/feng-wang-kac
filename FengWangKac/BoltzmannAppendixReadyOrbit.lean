import FengWangKac.BoltzmannAppendixFixedProfile

/-! # Propagation of an arbitrary admissible weighted profile up to its first excess -/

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

/-- Start from a guarded profile. The upper exponent need not be small. -/
theorem Ready.orbit_until (h : Ready s M f) (hb : b.Cutoff) (hγ : VerySoft γ)
    (hf : PositiveDensity f) (hs : 0 < s) (hg : Guard 2 (profile s f) L 1 1)
    (hk : M ≤ K) (ht : 0 < T) :
    ∃ u τ, τ ∈ Ioc (0:ℝ) T ∧ u 0 = f ∧ Orbit b γ u τ s ∧
      (τ < T → ∃ v, K < profile s (u τ) v) := by
  letI := hb.angleFinite
  obtain ⟨Λ,hp⟩ := maxwell_bounds (width_pos hs)
  have h₁ := inv_pos.mpr (unitScale_pos hs)
  have hpos (v) : 0 < profile s f v := mul_pos (exp_pos _) (hf.pos v)
  have h₂ := ((hpos 0).trans_le (h.1 0)).trans_le hk
  have h₃ := mul_pos h₁ h₂
  have h₄ (v) : |quotient s f v| ≤ (unitScale s)⁻¹ * K := by
    rw [quotient,abs_of_pos (mul_pos h₁ (hpos v))]
    exact mul_le_mul_of_nonneg_left ((h.1 v).trans hk) h₁.le
  obtain ⟨L',R,hL,_,hr⟩ := (hg.scale (unitScale s)⁻¹).restart le_rfl h₃ h₄
  obtain ⟨c,hc,hl⟩ := h.2.2
  obtain ⟨q,τ,J₀,R₀,ht',h₀,hq,hw⟩ := continue_until (ρ := angleMeasure b) hγ hp hr h₃ hL ht.le
  let u := fun t => dressed (width s) (q t)
  have hu : u 0 = f := by
    unfold u
    rw [h₀]
    exact dressed_quotient hs f
  have hn : normalized s u = q := normalized_dressed hs q
  have ho : Orbit b γ u τ s := by
    refine ⟨hb,hγ,hs,?_,?_,?_⟩
    · rw [hu]
      exact hf.mass
    · rw [hn]
      exact ⟨_,_,_,hq⟩
    rw [hn]
    refine hq.floor hγ hp (mul_pos h₁ hc) (fun v => ?_)
    rw [h₀,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl v) h₁.le
  have hem (hc' : τ < T) : ∃ v, K < profile s (u τ) v := by
    obtain ⟨v,hv⟩ := hw hc'
    change (unitScale s)⁻¹ * K < |q τ v| at hv
    rw [← hn,normalized,quotient,abs_mul,abs_of_pos h₁] at hv
    have hh := (mul_lt_mul_iff_right₀ h₁).mp hv
    have hv' : 0 < profile s (u τ) v := mul_pos (exp_pos _) (ho.positive ⟨ho.time,le_rfl⟩ v)
    exact ⟨v,by rwa [abs_of_pos hv'] at hh⟩
  refine ⟨u,τ,⟨?_,ht'⟩,hu,ho,hem⟩
  refine lt_of_le_of_ne ho.time fun hz => ?_
  obtain ⟨v,hv⟩ := hem (hz ▸ ht)
  rw [← hz,hu] at hv
  exact ((h.1 v).trans hk).not_gt hv

end Regularized
end Appendix

end FengWangKac.Boltzmann
