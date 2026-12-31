import FengWangKac.BoltzmannHSEaqDrift
import FengWangKac.BoltzmannHSEkProduct

/-! # A two-ball cover for reflected wide deflections without spatial cutoffs -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Frozen
def twoBalls (r : ℝ) (f : Velocity → ℝ) (x w v : Velocity) (σ : Direction) :=
  (closedBall (origin x w σ) (16*r)).indicator f v +
  (closedBall x (16*r)).indicator f v

theorem twoBalls_nn (hf : Density f) (r : ℝ) (x w v : Velocity) (σ : Direction) :
    0 ≤ twoBalls r f x w v σ :=
  add_nonneg (indicator_nonneg (fun _ _ => hf.nonneg _) _)
    (indicator_nonneg (fun _ _ => hf.nonneg _) _)

theorem twoBalls_meas (hf : Density f) (r : ℝ) (x w : Velocity) :
    Measurable (Function.uncurry (twoBalls r f x w)) := by
  have he : Measurable (fun p : Velocity × Direction => origin x w p.2) :=
    (origin_meas _ _).comp measurable_snd
  unfold Function.uncurry twoBalls
  refine Measurable.add ?_ ((hf.measurable.indicator measurableSet_closedBall).comp measurable_fst)
  simp only [indicator,mem_closedBall]
  exact Measurable.ite (measurableSet_le (measurable_fst.dist he) measurable_const)
    (hf.measurable.comp measurable_fst) measurable_const

theorem twoBalls_price (hf : Density f) (hc : ∀ y, (∫ v in closedBall y (16*r), f v) ≤ Z)
    (x w : Velocity) (σ : Direction) :
    Expected volume (fun v => twoBalls r f x w v σ) (Z+Z) := by
  have hh (y) : Expected volume ((closedBall y (16*r)).indicator f) Z :=
    ⟨hf.integrable.indicator measurableSet_closedBall,
      (integral_indicator measurableSet_closedBall).trans_le (hc y)⟩
  exact (hh _).add (hh _)

theorem wide_point (hb : Charges b ν₀ G) (hf : Density f) (hp : Probe r ψ)
    (hd : 32*r ≤ ‖x-w‖) (hγ : γ ∈ Icc (-3:ℝ) 0)
    {U : Orthogonal} (hU : U (incoming (x,w)) = (incoming (v,w):Velocity))
    (hV : U (incoming (v,w)) = (incoming (x,w):Velocity))
    (s : ℝ) (σ : Direction) :
    f v * |major b s (v,w) (turn U σ) * swing γ ψ x (v,w) (turn U σ)| ≤
      (64*‖x-w‖^γ * wide b (incoming (x,w)) s σ) * twoBalls r f x w v σ := by
  have hr := hp.radius
  have hd' : 0 < ‖x-w‖ := by linarith
  have hm : major b s (v,w) (turn U σ) = wide b (incoming (x,w)) s σ := by
    simp only [major,wide,bend,dot_turn U hU]
  have hh : 0 ≤ wide b (incoming (x,w)) s σ := wide_nn _ _ _ _
  rw [hm,abs_mul,abs_of_nonneg hh,swing,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (speed_nonneg _) _)]
  by_cases hz : wide b (incoming (x,w)) s σ = 0
  · simp [hz]
  rw [move]
  have ha := (hb.folded _ (wide_of_ne hz).2).1
  have hs : 0 ≤ speed (v,w)^γ := Real.rpow_nonneg (speed_nonneg _) _
  have hv := hf.nonneg v
  have hg : f v * (speed (v,w)^γ * |gain ψ x (v,w) (turn U σ)|) ≤
      64*‖x-w‖^γ * (closedBall (origin x w σ) (16*r)).indicator f v := by
    by_cases ht : Target x w v r σ
    · rw [indicator_of_mem (ht.ball ha hr),mul_comm _ (f v)]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hs (hp.bound _)).trans
        (comparable_power hγ hd' (ht.ratio ha hr (by linarith)).1)) hv
    rw [target_iff hU hV] at ht
    rw [gain,hp.zero _ (le_of_not_ge ht),abs_zero,mul_zero,mul_zero]
    exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => hf.nonneg _) _)
  have hl : f v * (speed (v,w)^γ * |ψ (v-x)|) ≤
      64*‖x-w‖^γ * (closedBall x (16*r)).indicator f v := by
    by_cases ht : ‖v-x‖ ≤ 2*r
    · have he : v ∈ closedBall x (16*r) := by rw [mem_closedBall,dist_eq_norm]; linarith
      rw [indicator_of_mem he,mul_comm _ (f v)]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hs (hp.bound _)).trans
        (comparable_power hγ hd' (speed_near (by linarith : ‖v-x‖ ≤ ‖x-w‖/2)))) hv
    rw [hp.zero _ (le_of_not_ge ht),abs_zero,mul_zero,mul_zero]
    exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => hf.nonneg _) _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (abs_sub _ _) hs) hh) hv).trans ?_
  unfold twoBalls
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hg hl) hh]

end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
