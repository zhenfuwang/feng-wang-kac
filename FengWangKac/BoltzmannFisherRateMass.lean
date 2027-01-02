import FengWangKac.BoltzmannFisherRatePropagation

/-! # Critical Morrey control from the absence of persistent supercritical caps -/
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
namespace FisherRate
open LocalMass.Interior CriticalBand Sharp.Rosenthal
open LocalFisher LossWindow CapMass
open Appendix.Regularized

theorem Exclusion.mass (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hs : 0 ≤ s) (hst : s < τ)
    (h : Exclusion u s T κ ν₀) :
    ∃ K, ∀ t ∈ Icc τ T, CriticalBand.Mass (u t) κ K := by
  have hν := hb.exponent.1
  have hu : ν₀ < 1 := by linarith [S.soft.1]
  have hk' : 0 < κ := by linarith
  obtain ⟨G,hg⟩ := LocalMass.charges hb hu
  let C := FreeCone.speed γ G κ (ν₀/12)
  have hC : 0 < C := FreeCone.speed_pos S.soft (one_pos.trans_le hg.size) (by positivity) κ
  let d := min (1/2/C) (2^ν₀-1)
  have hpow : 1 < (2:ℝ)^ν₀ := Real.one_lt_rpow (by norm_num) hν
  have hd : 0 < d := lt_min (by positivity) (sub_pos.mpr hpow)
  have hd' := (le_div_iff₀ hC).mp (min_le_left (1/2/C) (2^ν₀-1))
  have hd'' : 1+d ≤ 2^ν₀ := by unfold d; linarith [min_le_right (1/2/C) (2^ν₀-1)]
  obtain ⟨a,⟨ha₀,ha'⟩,ha⟩ := (((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (small_cost hν (sub_pos.mpr hst) (1+d))).and
    (small_cost one_pos one_pos (16^6))).exists
  rw [Real.rpow_one] at ha
  obtain ⟨K,hK₀,hK,hEx⟩ := ((eventually_ge_atTop (1/a^κ)).and
    ((eventually_ge_atTop (1:ℝ)).and (h d hd))).exists
  have hK' := one_pos.trans_le hK
  have coarse (R z : ℝ) (hR : a ≤ R) (hz : 0 ≤ z) : CapMass.path u R z ≤ K*R^κ :=
    CapMass.peak_le fun x => (le_abs_self _).trans ((sample_unit (hl.density _ hz)
      (probe_cap (ha₀.trans_le hR)) x).trans (((div_le_iff₀ (by positivity)).mp hK₀).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha₀.le hR hk'.le) hK'.le)))
  have small : ∀ r ∈ Ioc (0:ℝ) a, ∀ t ∈ Icc (τ-r^ν₀) T, CapMass.path u r t ≤ K*r^κ := by
    refine LogMorrey.descend a ?_
    intro r hr ih t ht
    have hr' := hr.1
    let s₀ := t-d*r^ν₀/K
    have h0 : τ-(1+d)*r^ν₀ ≤ s₀ := by
      unfold s₀
      linarith [ht.1,div_le_self (by positivity : 0 ≤ d*r^ν₀) hK]
    have hs₀ : s ≤ s₀ := by
      apply le_trans _ h0
      linarith [(mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr'.le hr.2 hν.le)
        (by positivity : 0 ≤ 1+d)).trans ha']
    have hc : ∀ z ∈ Icc s₀ t, ∀ R ≥ 2*r, CapMass.path u R z ≤ K*R^κ := by
      intro z hz R hR
      rcases le_total R a with h₁ | h₁
      · have h₂ := mul_le_mul_of_nonneg_right hd'' (by positivity : 0 ≤ r^ν₀)
        rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr'.le] at h₂
        exact ih R ⟨hR,h₁⟩ z ⟨(sub_le_sub_left
          (h₂.trans (Real.rpow_le_rpow (by positivity) hR hν.le)) _).trans
            (h0.trans hz.1),hz.2.trans ht.2⟩
      exact coarse R z h₁ ((hs.trans hs₀).trans hz.1)
    by_contra! hv
    apply hEx r ⟨hr',by linarith [hr.2]⟩ t ht.2 hs₀ (fun z hz => hc z (Ioo_subset_Icc_self hz))
    exact persist hl hb hg hu hr' he hk' (by linarith [hr.2]) hK (hs.trans hs₀) hc
      hd' (sub_sub_cancel _ _) hv
  refine ⟨128*K,fun t ht => ?_⟩
  have ht' := (hs.trans hst.le).trans ht.1
  have hf := hl.density _ ht'
  refine ⟨hf,by linarith,fun r hr x => (peak_ball hf hr x).trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total r a with h₁|h₁
  · exact small r ⟨hr,h₁⟩ t ⟨(sub_le_self _ (by positivity)).trans ht.1,ht.2⟩
  exact coarse r t h₁ ht'

end FisherRate
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
