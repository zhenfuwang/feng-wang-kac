import FengWangKac.BoltzmannHSEanParameters

/-! # Absolute integrability of the reserve operator -/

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

def reserveField (b : Angular) (s X : ℝ) (ψ f : Velocity → ℝ) (x : Velocity)
    (p : Velocity × Direction) :=
  bump ‖x-p.1‖ * (ribbon b (incoming (x,p.1)) s p.2 * step X ψ f x p.1 p.2)

theorem reserve_eq (b : Angular) (s X : ℝ) (ψ f : Velocity → ℝ) (x w : Velocity) :
    reserve b s X ψ f x w = ∫ σ, reserveField b s X ψ f x (w,σ) ∂surface := by
  rw [reserve,← integral_const_mul]
  rfl

theorem bump_int (x : Velocity) : Integrable (fun w => bump ‖x-w‖) := by
  have hi : IntegrableOn (fun _ => (1:ℝ)) (closedBall x 2) :=
    integrableOn_const measure_closedBall_lt_top.ne
  refine (hi.integrable_indicator measurableSet_closedBall).mono'
    (bump_cont.measurable.comp (measurable_const.sub measurable_id).norm).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (bump_mem _).1]
  by_cases hw : w ∈ closedBall x 2
  · rw [indicator_of_mem hw]
    exact (bump_mem _).2
  rw [indicator_of_notMem hw]
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hw
  exact le_of_eq (by_contra fun h => hw (bump_pos h).2.le)

theorem reserve_meas (hp : Probe r ψ) (hf : Density f) (b : Angular)
    (s X : ℝ) (x : Velocity) : Measurable (reserveField b s X ψ f x) := by
  have ha : Measurable (fun p : Velocity × Direction => dot (incoming (x,p.1)) p.2) := by
    have hh := measurable_cosine.comp
      (show Measurable (fun p : Velocity × Direction => ((x,p.1),p.2)) from
        (measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    simp only [Function.comp_def,Function.uncurry,cosine] at hh
    exact hh
  have hb : Measurable (fun p : Velocity × Direction => ribbon b (incoming (x,p.1)) s p.2) :=
    Measurable.ite ((measurable_arccos.comp ha) measurableSet_Ioc)
      (b.measurable.comp ha) measurable_const
  exact (bump_cont.measurable.comp (measurable_const.sub measurable_fst).norm).mul
    (hb.mul (step_meas hp hf X x))

theorem reserve_joint (hb : Charges b ν₀ G) (hp : Probe r ψ) (hf : Density f)
    (hs : 0 < s) (X : ℝ) (x : Velocity) :
    Integrable (reserveField b s X ψ f x) (volume.prod surface) := by
  have hm := reserve_meas hp hf b s X x
  have hi : Expected volume (fun w => bump ‖x-w‖ * (2*(G*s^(-ν₀))))
      (∫ w, bump ‖x-w‖ * (2*(G*s^(-ν₀)))) := ⟨(bump_int x).mul_const _,le_rfl⟩
  refine from_abs hm (Fisher.Temporal.joint hm.abs (fun _ => abs_nonneg _) hi ?_).integrable
  filter_upwards with w
  have hh := ((ribbon_bound hb (incoming (x,w)) hs).scale
    (by norm_num : (0:ℝ) ≤ 2)).scale (bump_mem ‖x-w‖).1
  have hy := hm.abs.comp
    (show Measurable (fun σ : Direction => (w,σ)) from measurable_const.prodMk measurable_id)
  refine hh.mono hy (fun _ => abs_nonneg _) ?_
  intro σ
  dsimp only [Function.comp_def,reserveField]
  rw [abs_mul,abs_mul,abs_of_nonneg (bump_mem _).1,abs_of_nonneg (ribbon_nn _ _ _ _)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (step_abs hp hf X x w σ)
    (ribbon_nn _ _ _ _)).trans_eq (mul_comm _ _)) (bump_mem _).1

theorem reserve_int (hb : Charges b ν₀ G) (hp : Probe r ψ) (hf : Density f)
    (hs : 0 < s) (X : ℝ) (x : Velocity) :
    Integrable (reserve b s X ψ f x) := by
  have he : reserve b s X ψ f x = fun w => ∫ σ, reserveField b s X ψ f x (w,σ) ∂surface :=
    funext (reserve_eq _ _ _ _ _ _)
  rw [he]
  exact (reserve_joint hb hp hf hs X x).integral_prod_left

theorem reserve_zero (hs : Separation K A L r) (hw : w ∈ closedBall x (L*r))
    (b : Angular) (s X : ℝ) (ψ f : Velocity → ℝ) :
    reserve b s X ψ f x w = 0 := by
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hw
  have hz : bump ‖x-w‖ = 0 := by_contra fun hh =>
    (hw.trans_lt hs.support).not_ge (bump_pos hh).1.le
  rw [reserve,hz,zero_mul]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
