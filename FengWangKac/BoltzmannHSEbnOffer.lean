import FengWangKac.BoltzmannHSEbnCenter

/-! # Gain in the angular damping reserve from existing Hölder continuity -/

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

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap
def cost (M δ K r : ℝ) :=
  (π*4/3*6^3)*(8/K*((π*4/3*r^3)*(M*(7*K*r)^δ)))

theorem cost_nn (hM : 0 ≤ M) (hK : 1 ≤ K) (hr : 0 < r) (δ : ℝ) :
    0 ≤ cost M δ K r := by unfold cost; positivity

theorem improved_offer (hf : Density f) (hg : Controlled (value f) (X+4) M δ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hr : 0 < r) (hx : ‖x‖ ≤ X)
    (hK : 1 ≤ K) (hs : 7*K*r ≤ 4) (hh : ‖h‖ ≤ r) :
    Offer X K r (cost M δ K r) (gap r h) f x := by
  intro t ht
  have ht' : 0 < t := by linarith [le_mul_of_one_le_left hr.le hK,ht.1]
  let C := area r * value f x
  let Y := 8/K*((π*4/3*r^3)*(M*(7*K*r)^δ))
  let j := t⁻¹ • h
  let F := centered f x r t C
  let G := centered f (x+h) r t C
  have hi : Integrable F := centered_int hf hr _ _ _
  have hj : Integrable G := centered_int hf hr _ _ _
  have hk := hj.comp_add_right j
  have hm : IntegrableOn (fun _ => Y) (closedBall (0:Velocity) 6) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have he : smoothed (gap r h) f x t = ∫ z, F z - G (z+j) := by
    rw [integral_sub hi hk,integral_add_right_eq_self]
    unfold F G
    rw [centered_eq hf hr,centered_eq hf hr,smoothed_gap hf hr]
    ring
  refine (mul_le_mul_of_nonneg_left ?_ (gate_nn _ _)).trans
    (mul_le_of_le_one_left (cost_nn hM hK hr δ) (gate_le _ _))
  rw [he]
  refine (integral_mono (hi.sub hk) (hm.integrable_indicator measurableSet_closedBall)
    fun z => ?_).trans_eq ?_
  · change F z - G (z+j) ≤ _
    unfold F G j
    rw [centered_sub ht']
    by_cases hz : z ∈ closedBall (0:Velocity) 6
    · rw [indicator_of_mem hz]
      rw [mem_closedBall,dist_zero_right] at hz
      have hp : ‖x-(x-t • z)‖+r ≤ 7*K*r := by
        rw [sub_sub_cancel,norm_smul,Real.norm_of_nonneg ht'.le]
        linarith [mul_le_mul_of_nonneg_left hz ht'.le,ht.2,le_mul_of_one_le_left hr.le hK]
      refine (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul (bump_move hr hK ht.1 hh _) ?_ (abs_nonneg _) (by positivity)))
      exact (sample_const hf hg hM hδ hr hx hp hs).trans
        (mul_le_mul_of_nonneg_right (area_upper hr) (by positivity))
    rw [indicator_of_notMem hz]
    rw [mem_closedBall,dist_zero_right] at hz
    rw [bump_shift_zero hr hK ht.1 hh (le_of_not_ge hz),zero_mul]
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
    volume_velocity_ball _ (by norm_num : (0:ℝ) ≤ 6)]
  rfl

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
