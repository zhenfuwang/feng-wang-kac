import FengWangKac.BoltzmannHSEajFixed

/-! # Integrated comparison with frozen grazing collisions -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

theorem local_freeze (hb : Charges b ν₀ G) (hp : Probe r ψ)
    (hγ : γ ∈ Icc (-3:ℝ) 0) (hA : 1 ≤ A) (hd : 16*A*r ≤ ‖x-w‖) (v : Velocity) :
    |portion (minor b (A*r/‖x-w‖)) γ ψ x (v,w) -
      (∫ σ, still b γ (A*r/‖x-w‖) ψ x w v σ ∂surface)| ≤
      (closedBall x (8*A*r)).indicator (fun _ => 11264*A*‖x-w‖^γ) v *
        (G*(A*r/‖x-w‖)^(1-ν₀)) := by
  obtain ⟨U,hU,hh⟩ := couple v x w
  let s := A*r/‖x-w‖
  have hr := hp.radius
  have hd' : 0 < ‖x-w‖ := (show 0 < 16*A*r by positivity).trans_le hd
  have hs : 0 < s := by unfold s; positivity
  let F := fun σ => minor b s (v,w) σ * swing γ ψ x (v,w) σ
  have hi : Integrable F surface := (minor_part b s).int hb hp γ x (v,w)
  have hj : Integrable (fun σ => F (turn U σ)) surface :=
    ((turn_preserving U).integrable_comp_emb (turn U).measurableEmbedding).mpr hi
  have hk := still_int hb hp hs γ x w v
  change |(∫ σ, F σ ∂surface) - (∫ σ, still b γ s ψ x w v σ ∂surface)| ≤ _
  rw [← (turn_preserving U).integral_comp' F,← integral_sub hj hk]
  let c := (closedBall x (8*A*r)).indicator (fun _ => 11264*A*‖x-w‖^γ) v
  have hc : 0 ≤ c := indicator_nonneg (fun _ _ => by positivity) v
  have ht := (hb.short (incoming (x,w)) hs).scale hc
  refine abs_integral_le_integral_abs.trans ((integral_mono (hj.sub hk).abs ht.integrable
    (fun σ => ?_)).trans ht.le)
  change |F (turn U σ) - still b γ s ψ x w v σ| ≤ _
  have hu : minor b s (v,w) (turn U σ) = brief b (incoming (x,w)) s σ := by
    simp only [minor,brief,bend,dot_turn U hU]
  unfold F
  rw [hu,still,← mul_sub]
  exact brief_error hp hγ hA hd (by rw [bend,bend,dot_turn U hU]) (hh σ) b

theorem rate_compare (hb : Charges b ν₀ G) (hf : Slice f ν₀ X B P)
    (hp : Probe r ψ) (hγ : γ = -2-2*ν₀)
    (hA : 1 ≤ A) (hd : 16*A*r ≤ ‖x-w‖) :
    partialRate (minor b (A*r/‖x-w‖)) γ X ψ f x w -
      fixedRate b γ (A*r/‖x-w‖) X ψ f x w ≤
      (gate X x * (∫ v in closedBall x (8*A*r), f v)) *
        (11264*A*‖x-w‖^γ) * (G*(A*r/‖x-w‖)^(1-ν₀)) := by
  have hr := hp.radius
  have hd' : 0 < ‖x-w‖ := (show 0 < 16*A*r by positivity).trans_le hd
  have hs : 0 < A*r/‖x-w‖ := by positivity
  have hj := fixed_int hb hp hf.basic hs γ x w
  rw [partialRate,fixedRate,← mul_sub,
    ← integral_sub ((minor_part b _).along hb hγ hf hp x w) hj,
    mul_assoc (gate X x),mul_assoc (gate X x),← integral_indicator measurableSet_closedBall,
    ← integral_mul_const,← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ (gate_nn _ _)
  refine integral_mono (((minor_part b _).along hb hγ hf hp x w).sub hj)
    (((hf.basic.integrable.indicator measurableSet_closedBall).mul_const _).mul_const _) fun v => ?_
  have hh := local_freeze hb hp (endpoint_soft ⟨hf.positive,hf.below⟩ hγ) hA hd v
  dsimp only
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) (hf.basic.nonneg v)).trans_eq ?_
  by_cases h : v ∈ closedBall x (8*A*r)
  · rw [indicator_of_mem h,indicator_of_mem h]
    ring
  rw [indicator_of_notMem h,indicator_of_notMem h]
  ring

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
