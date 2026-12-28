import FengWangKac.KacGaussianSeparation
import FengWangKac.KacProcessInitial

/-! # An integrable inverse-square cost for every particle pair -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

def PairCost (W : RadialWeight N) : Prop :=
  ∀ ⦃i j : Fin N⦄, i ≠ j → Integrable (fun V => cost (V i - V j)) W.law

theorem cost_measurable : Measurable cost :=
  measurable_const.add (measurable_id.norm.pow_const 2).inv

theorem gaussian_pair_cost (W : RadialWeight N) (hc : 0 < c)
    (he : ∀ V, W.density V = C * exp (-c * energy V)) : PairCost W := by
  intro i j hij
  have hr : Integrable (fun V => radialCost (V i - V j)) W.law := by
    rw [W.integrable_iff]
    refine ((gaussian_relative hij hc).const_mul C).congr (ae_of_all _ fun V => ?_)
    simp only [he]
    ring
  have hm : Measurable (fun V : Configuration N => cost (V i - V j)) :=
    cost_measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  refine ((integrable_const (2:ℝ)).add hr).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun V => ?_)
  rw [Real.norm_of_nonneg (cost_pos _).le]
  simpa using split_cost zero_lt_one le_rfl (V i - V j)

theorem packet_with_cost {p : Velocity → ℝ} (hp : InitialDensity a p) (N : ℕ) :
    ∃ W : RadialWeight N, Packet W (tensorDensity p) ∧ PairCost W := by
  obtain ⟨C,hC,c,hc,_,_,_,_,_,hb,_,hj⟩ := hp.integrable_radial_sandwich N
  let W : RadialWeight N := ⟨fun x => C * exp (-c * x),by fun_prop,
    fun x _ => mul_pos hC (exp_pos _),hj⟩
  exact ⟨W,⟨tensorDensity_integrable (Integrable.of_integral_ne_zero
    (hp.mass.trans_ne one_ne_zero)),ae_of_all _ (fun V => (tensorDensity_pos hp.pos V).le),
    ae_of_all _ (fun V => (hb V).2)⟩,gaussian_pair_cost W hc (C := C) fun _ => rfl⟩

end FengWangKac.KacProcess
