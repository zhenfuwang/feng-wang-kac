import FengWangKac.BoltzmannPeakAbsolutePairs

/-! # Uniform Lipschitz control of the part above a positive cutoff -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical.Variation
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
open Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {Z₀ Z₁ : ℝ → ℝ} {E₀ : Set ℝ} {a₀ a₁ a₂ d₁ V₀ A₀ : ℝ}
variable {ξ : Velocity} {m₁ : ℕ}
variable {E₁ : Set ℝ} {E₂ : ℕ → Set ℝ}
open scoped Interval NNReal
variable {I₀ : ℕ → ℝ × ℝ} {J₀ : Finset ℕ} {F₀ : ℝ → ℝ}
variable {X₀ : Set (ℝ × ℝ)} {x₀ y₀ : ℝ}

theorem local_power (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hr : t ∈ smoothTimes u) (p : ℝ) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 t, LipschitzOnWith K (reciprocal (version S φ) p) U := by
  obtain ⟨a,b,ht,_,hs⟩ := chart H hl hb hr
  let Y := fun t => height (version S φ t)
  have hy : ContinuousAt Y t := (height_cont hs).continuousAt (isOpen_Ioo.mem_nhds ht)
  obtain ⟨K,V,hV,hv⟩ := (Real.hasStrictDerivAt_rpow_const_of_ne
    (on_regular H hl hb hr).1.ne' (-p)).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨M,hM,hm⟩ := height_lipschitz hs
  let U := Ioo a b ∩ Y ⁻¹' V
  have hu : U ∈ 𝓝 t := inter_mem (isOpen_Ioo.mem_nhds ht) (hy.preimage_mem_nhds hV)
  have hlip : LipschitzOnWith ⟨M,hM⟩ Y U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hx s hy
    rw [Real.dist_eq,Real.dist_eq]
    have hh := hm s hy.1 r hx.1
    rw [abs_sub_comm] at hh
    exact abs_le.mpr ⟨by change -(M*|r-s|) ≤ _; linarith only [hh],hm r hx.1 s hy.1⟩
  exact ⟨_,U,hu,hv.comp hlip (fun _ h => h.2)⟩

theorem upper (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 < s) (hp : 0 < p) (hδ : 0 < δ) (T : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t => max (reciprocal (version S φ) p t) δ) (Icc s T) := by
  have hc (t) (ht : t ∈ Icc s T) :=
    (continuous_power H hl hb hp).continuousAt (isOpen_Ioi.mem_nhds
      (show t ∈ Ioi 0 from hs.trans_le ht.1))
  refine compact_bound isCompact_Icc (fun t ht => (hc t ht).max continuousAt_const) ?_
  intro t ht
  by_cases he : t ∈ singular u
  · have hx := (hc t ht).eventually (gt_mem_nhds
      ((singular_zero H hl hb he hp).trans_lt hδ))
    let U := {r | reciprocal (version S φ) p r < δ}
    refine ⟨0,U,hx,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    rw [max_eq_right (le_of_lt hx),max_eq_right (le_of_lt hy),dist_self]
    positivity
  obtain ⟨K,U,hU,hu⟩ := local_power H hl hb (show t ∈ smoothTimes u from
    ⟨hs.trans_le ht.1,he⟩) p
  exact ⟨_,U,hU,(LipschitzWith.id.max_const δ).comp_lipschitzOnWith hu⟩

end SharpPeak.Physical.Variation
end FengWangKac.Boltzmann.Continuation.Partial
