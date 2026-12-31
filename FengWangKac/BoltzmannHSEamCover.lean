import FengWangKac.BoltzmannHSEalFibers

/-! # Averaging the translated support of the wide-angle gain -/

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

open Classical in
def gainCover (X r : ℝ) (x w v : Velocity) (σ : Direction) :=
  if v ∈ closedBall (origin x w σ) (16*r) then gate X (origin x w σ) else 0

theorem gainCover_mem (X r : ℝ) (x w v : Velocity) (σ : Direction) :
    gainCover X r x w v σ ∈ Icc (0:ℝ) 1 := by
  unfold gainCover
  split
  · exact ⟨gate_nn _ _,gate_le _ _⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem gainCover_meas (X r : ℝ) (x w : Velocity) :
    Measurable (Function.uncurry (gainCover X r x w)) := by
  have he : Measurable (fun p : Velocity × Direction => origin x w p.2) :=
    (origin_meas x w).comp measurable_snd
  refine Measurable.ite ?_ (((loc_cont X).measurable.comp he).pow_const (3:ℕ))
    measurable_const
  simp only [mem_closedBall]
  exact measurableSet_le (measurable_fst.dist he) measurable_const

def arrival (b : Angular) (X r s : ℝ) (x w v : Velocity) (σ : Direction) :=
  wide b (incoming (x,w)) s σ * gainCover X r x w v σ

theorem arrival_nn (b : Angular) (X r s : ℝ) (x w v : Velocity) (σ : Direction) :
    0 ≤ arrival b X r s x w v σ :=
  mul_nonneg (wide_nn _ _ _ _) (gainCover_mem _ _ _ _ _ _).1

theorem arrival_meas (b : Angular) (X r s : ℝ) (x w : Velocity) :
    Measurable (Function.uncurry (arrival b X r s x w)) :=
  ((wide_meas b (incoming (x,w)) s).comp measurable_snd).mul (gainCover_meas X r x w)

theorem arrival_int (hb : Charges b ν₀ G) (X r : ℝ) (x w v : Velocity) (hs : 0 < s) :
    Integrable (arrival b X r s x w v) surface := by
  have hm := (arrival_meas b X r s x w).comp
    (show Measurable (fun σ : Direction => (v,σ)) from measurable_const.prodMk measurable_id)
  simp only [Function.comp_def,Function.uncurry] at hm
  refine (hb.long (incoming (x,w)) hs).integrable.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun σ => ?_)
  rw [Real.norm_of_nonneg (arrival_nn _ _ _ _ _ _ _ _)]
  exact mul_le_of_le_one_right (wide_nn _ _ _ _) (gainCover_mem _ _ _ _ _ _).2

theorem arrival_joint (hb : Charges b ν₀ G) (hf : Density f)
    (X r : ℝ) (x w : Velocity) (hs : 0 < s) :
    Integrable (fun p : Velocity × Direction => f p.1 * arrival b X r s x w p.1 p.2)
      (volume.prod surface) := by
  have hm := (hf.measurable.comp measurable_fst).mul (arrival_meas b X r s x w)
  refine (hf.integrable.mul_prod (hb.long (incoming (x,w)) hs).integrable).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg _) (arrival_nn _ _ _ _ _ _ _ _))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (wide_nn _ _ _ _) (gainCover_mem _ _ _ _ _ _).2) (hf.nonneg _)

theorem arrival_rate (hb : Charges b ν₀ G) (hf : Slice f ν₀ X B P)
    (hc : Cap f X r B Z) (hu : 32*r ≤ √r) (hs : 0 < s) (x w : Velocity) :
    Expected volume (fun v => f v * ∫ σ, arrival b X r s x w v σ ∂surface)
      ((5120*16^3*Z)*(G*s^(-ν₀))) := by
  have hi := arrival_joint hb hf.basic X r x w hs
  have he := (hb.long (incoming (x,w)) hs).scale (show 0 ≤ 5120*16^3*Z by
    have := hc.positive
    positivity)
  simp_rw [← integral_const_mul]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  refine (integral_mono hi.integral_prod_right he.integrable (fun σ => ?_)).trans he.le
  let V := origin x w σ
  have hh : (fun v => f v * arrival b X r s x w v σ) = fun v =>
      wide b (incoming (x,w)) s σ * (gate X V * (closedBall V (16*r)).indicator f v) := by
    funext v
    unfold arrival gainCover V
    by_cases hv : v ∈ closedBall (origin x w σ) (16*r)
    · rw [if_pos hv,indicator_of_mem hv]
      ring
    rw [if_neg hv,indicator_of_notMem hv]
    ring
  dsimp only
  rw [hh,integral_const_mul,integral_const_mul,integral_indicator measurableSet_closedBall]
  exact (mul_le_mul_of_nonneg_left
    (hc.remote hf (by norm_num : (1:ℝ) ≤ 16) (by linarith) V)
    (wide_nn _ _ _ _)).trans_eq (mul_comm _ _)

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
