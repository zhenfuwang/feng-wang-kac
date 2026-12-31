import FengWangKac.BoltzmannHSEbpRadial

/-! # Volume budgets for both ends of a reflected angular event -/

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

variable {j j₀ : Direction → ℝ}
open scoped Classical

def screen (r : ℝ) (x w : Velocity) (σ : Direction) (v : Velocity) : ℝ :=
  (if v ∈ closedBall (origin x w σ) (16*r) then 1 else 0) +
  (if v ∈ closedBall x (2*r) then 1 else 0)

def bulk := (π*4/3)*(16^3+2^3)

theorem bulk_pos : 0 < bulk := by unfold bulk; positivity

theorem screen_mem (r : ℝ) (x w : Velocity) (σ : Direction) (v : Velocity) :
    screen r x w σ v ∈ Icc (0:ℝ) 2 := by
  unfold screen
  split_ifs <;> constructor <;> norm_num

theorem screen_meas (r : ℝ) (x w : Velocity) :
    Measurable (Function.uncurry (screen r x w)) := by
  have he : Measurable (fun p : Direction × Velocity => origin x w p.1) :=
    (origin_meas x w).comp measurable_fst
  refine (Measurable.ite ?_ measurable_const measurable_const).add
    (Measurable.ite ?_ measurable_const measurable_const)
  · simp only [mem_closedBall]
    exact measurableSet_le (measurable_snd.dist he) measurable_const
  exact measurable_snd measurableSet_closedBall

theorem screen_expected (hr : 0 < r) (x w : Velocity) (σ : Direction) :
    Expected volume (screen r x w σ) (bulk*r^3) := by
  have hh (y : Velocity) (s : ℝ) (hs : 0 ≤ s) :
      Expected volume (fun v : Velocity => if v ∈ closedBall y s then (1:ℝ) else 0)
        (π*4/3*s^3) := by
    have hi : IntegrableOn (fun _ => (1:ℝ)) (closedBall y s) :=
      integrableOn_const measure_closedBall_lt_top.ne
    change Expected volume ((closedBall y s).indicator (fun _ => (1:ℝ))) _
    refine ⟨hi.integrable_indicator measurableSet_closedBall,?_⟩
    rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
      volume_velocity_ball _ hs,mul_one]
  exact ((hh (origin x w σ) (16*r) (by positivity)).add
    (hh x (2*r) (by positivity))).trans (le_of_eq (by unfold bulk; ring))

def channel (r : ℝ) (x w : Velocity) (j : Direction → ℝ) (v : Velocity) :=
  ∫ σ, j σ * screen r x w σ v ∂surface

theorem channel_nn (hj : ∀ σ, 0 ≤ j σ) (r : ℝ) (x w v : Velocity) :
    0 ≤ channel r x w j v :=
  integral_nonneg fun σ => mul_nonneg (hj σ) (screen_mem _ _ _ _ _).1

theorem channel_int (hj : ∀ σ, 0 ≤ j σ) (hi : Integrable j surface)
    (r : ℝ) (x w v : Velocity) :
    Integrable (fun σ => j σ * screen r x w σ v) surface := by
  have hm := (screen_meas r x w).comp
    (show Measurable (fun σ : Direction => (σ,v)) from measurable_id.prodMk measurable_const)
  simp only [Function.comp_def,Function.uncurry] at hm
  refine (hi.mul_const (2:ℝ)).mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (ae_of_all _ fun σ => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hj _) (screen_mem _ _ _ _ _).1)]
  exact mul_le_mul_of_nonneg_left (screen_mem _ _ _ _ _).2 (hj _)

theorem channel_expected (hr : 0 < r) (hj : ∀ σ, 0 ≤ j σ)
    (hm : Measurable j) (he : Expected surface j C) (x w : Velocity) :
    Expected volume (channel r x w j) (bulk*r^3*C) := by
  have hb := bulk_pos
  have hi := he.scale (show 0 ≤ bulk*r^3 by positivity)
  have ht := Fisher.Temporal.joint ((hm.comp measurable_fst).mul (screen_meas r x w))
    (fun p => mul_nonneg (hj p.1) (screen_mem _ _ _ _ _).1) hi
    (ae_of_all _ (fun σ => ((screen_expected hr x w σ).scale (hj σ)).trans (mul_comm _ _).le))
  refine ⟨ht.integrable.integral_prod_right,?_⟩
  have hh := ht.le
  rw [integral_prod_symm _ ht.integrable] at hh
  exact hh

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
