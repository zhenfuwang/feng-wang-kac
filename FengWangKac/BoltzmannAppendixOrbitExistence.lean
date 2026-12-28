import FengWangKac.BoltzmannAppendixOrbit

/-! # A positive conservative regularization up to the first possible amplitude obstruction -/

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

/-- The only possible early endpoint is certified by a strict violation of
the prescribed bound on the quotient by the unnormalized Gaussian. -/
theorem orbit_until (hb : b.Cutoff) (hγ : VerySoft γ) (hf : Datum f C a L)
    (hs : s ∈ Ioc (0:ℝ) 1) (hd : 0 < d) (ha : s ≤ a-d)
    (he : δ ∈ Ioc (0:ℝ) 1) (hk : startPrice C d ≤ K) (ht : 0 < T) :
    ∃ u τ, τ ∈ Ioc (0:ℝ) T ∧ u 0 = approximation f s δ ∧ Orbit b γ u τ s ∧
      (τ < T → ∃ v, K < profile s (u τ) v) := by
  letI := hb.angleFinite
  obtain ⟨Λ,hp⟩ := maxwell_bounds (width_pos hs.1)
  have hδ := Ioc_subset_Icc_self he
  obtain ⟨⟨L',R,hL,hg⟩,c,hc,hl⟩ := quotient_datum hf hs hd ha he hk
  have h₁ := unitScale_pos hs.1
  have h₂ := (startPrice_pos _ _).trans_le hk
  obtain ⟨q,τ,M,R₀,ht',h₀,hq,hw⟩ := continue_until (ρ := angleMeasure b) hγ hp hg
    (mul_pos (inv_pos.mpr h₁) h₂) hL ht.le
  let u := fun t => dressed (width s) (q t)
  have hu : u 0 = approximation f s δ := by
    unfold u
    rw [h₀,dressed_quotient hs.1]
  have hn : normalized s u = q := normalized_dressed hs.1 q
  have hd' := mix_density hf.density (tail_density hs.1.le) hδ
  have ho : Orbit b γ u τ s := by
    refine ⟨hb,hγ,hs.1,?_,?_,?_⟩
    · rw [hu]
      exact hd'.mass
    · rw [hn]
      exact ⟨_,_,_,hq⟩
    rw [hn]
    exact hq.floor hγ hp hc (by rw [h₀]; exact hl)
  have hem (hc' : τ < T) : ∃ v, K < profile s (u τ) v := by
    obtain ⟨v,hv⟩ := hw hc'
    rw [← hn,normalized,quotient,abs_mul,abs_of_pos (inv_pos.mpr h₁)] at hv
    have hh := (mul_lt_mul_iff_right₀ (inv_pos.mpr h₁)).mp hv
    have hv' : 0 < profile s (u τ) v := mul_pos (exp_pos _) (ho.positive ⟨ho.time,le_rfl⟩ v)
    exact ⟨v,by rwa [abs_of_pos hv'] at hh⟩
  refine ⟨u,τ,⟨?_,ht'⟩,hu,ho,hem⟩
  refine lt_of_le_of_ne ho.time fun hz => ?_
  obtain ⟨v,hv⟩ := hem (hz ▸ ht)
  rw [← hz,hu] at hv
  exact ((initial_cap hf hs hd ha hδ v).trans hk).not_gt hv

end Regularized
end Appendix

end FengWangKac.Boltzmann
