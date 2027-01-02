import FengWangKac.BoltzmannMixedDensityExclusion

/-! # Asymptotically small time occupancy of thick plates from a weak excess estimate -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace MixedDensity
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch Superlevel FisherRate

theorem Tail.often (h : Tail u s T P α q X)
    (hl : S.Limit φ u) (hs : 0 ≤ s) (he : α+(κ-3)*(1-P) = κ+ν/q)
    (hq : 0 < q) (ha : α < 2) : Often u s T κ ν := by
  intro δ hd η hη ε hε
  let B := η/(2^α*δ^(1-P))
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨J,hJ,h₁⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (large_cost (mul_pos (sub_pos.mpr ha) hq) hε (X/B^q))).exists
  have hj := one_pos.trans_le hJ
  have h₂ : η*J^2/((2*J)^α*δ^(1-P)) = B*J^(2-α) := by
    rw [Real.mul_rpow (by norm_num) hj.le,Real.rpow_sub hj,Real.rpow_ofNat]
    unfold B
    ring
  refine ⟨J,hJ,fun r hr => ?_⟩
  let F := layers u s T (2*J*r) (δ*r^(κ-3)) (η*J^2*r^κ)
  refine ⟨toMeasurable volume F,measurableSet_toMeasurable _ _,?_,?_,?_⟩
  · rw [measure_toMeasurable]
    exact measure_ne_top_of_subset (s := Ioo s T) (fun _ ht => ht.1) measure_Ioo_lt_top.ne
  · rw [measureReal_def,measure_toMeasurable,← measureReal_def]
    have h₃ := h.scale he hq (by positivity : 0 < 2*J) hr hd (by positivity : 0 < η*J^2)
    rw [h₂,Real.mul_rpow hB.le (by positivity),← Real.rpow_mul hj.le] at h₃
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hr.le ν))
    rw [Real.rpow_neg hj.le]
    unfold F
    field_simp at h₃ ⊢
    linarith only [h₃]
  intro t ht hF x e
  have hf := hl.density _ (hs.trans ht.1.le)
  refine (setIntegral_mono_set
    (excess_int hf (by positivity : 0 ≤ δ*r^(κ-3))).integrableOn (ae_of_all _ (excess_nn _ _))
    (show plate x e J r ⊆ closedBall x (2*J*r) from inter_subset_left).eventuallyLE).trans ?_
  exact le_of_not_gt fun hv => hF (subset_toMeasurable volume F ⟨ht,x,hv⟩)

theorem Tail.regular (h : Tail u s T P α q X) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ+ν₀ < -2)
    (hs : 0 ≤ s) (ht : s < T) (he : α+(-γ-ν₀-3)*(1-P) = -γ-ν₀+ν₀/q)
    (hq : 0 < q) (hp : 1 < P*q) (ha : α < 2) :
    Partial.LocallyBounded u T := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between ht
  obtain ⟨K,hm⟩ := (h.exclusion hl hs he hq hp).mass hl hb (by ring) (by linarith) hs hτ
  have hs' := hs.trans hτ.le
  have hw := (h.shrink hτ.le).often hl hs' he hq ha
  exact hw.frequency.regular hl hb hc hs' hτ' (hm _ (left_mem_Icc.mpr hτ'.le)).bound hm

end MixedDensity
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
