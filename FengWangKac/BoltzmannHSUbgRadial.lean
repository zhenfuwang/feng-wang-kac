import FengWangKac.BoltzmannHSUbfClose

/-! # Near and far radial portions of one reference transfer -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}

def potential (q : ℝ) (f : Velocity → ℝ) (w z : Velocity) := ‖z‖^q * f (w-z)

def PotentialBound (q : ℝ) (f : Velocity → ℝ) (B : ℝ) :=
  ∀ w, Expected volume (potential q f w) B

def innerCut (ρ r : ℝ) (a : ℝ) := if r ≤ ρ then a else 0
def rim (ρ r : ℝ) (a : ℝ) := if ρ ≤ r then a else 0

theorem innerCut_nn (ρ r : ℝ) (hx : 0 ≤ x) : 0 ≤ innerCut ρ r x := by
  unfold innerCut
  split <;> first | assumption | exact le_rfl

theorem rim_nn (ρ r : ℝ) (hx : 0 ≤ x) : 0 ≤ rim ρ r x := by
  unfold rim
  split <;> first | assumption | exact le_rfl

theorem innerCut_meas {u z : Ω → ℝ} (ρ : ℝ) (hu : Measurable u) (hz : Measurable z) :
    Measurable fun j₀ => innerCut ρ (u j₀) (z j₀) :=
  Measurable.ite (measurableSet_le hu measurable_const) hz measurable_const

theorem rim_meas {u z : Ω → ℝ} (ρ : ℝ) (hu : Measurable u) (hz : Measurable z) :
    Measurable fun j₀ => rim ρ (u j₀) (z j₀) :=
  Measurable.ite (measurableSet_le measurable_const hu) hz measurable_const

theorem innerCut_power (hq : q ≤ γ) (hγ : γ < 0) (hρ : 0 < ρ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^γ * innerCut ρ x y ≤ ρ^(γ-q) * (x^q*y) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_rpow hγ.ne,zero_mul]
    positivity
  unfold innerCut
  split
  · rename_i h'
    have hr := Real.rpow_le_rpow hx h' (sub_nonneg.mpr hq)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hy
    exact le_trans (by rw [← Real.rpow_add h,sub_add_cancel])
      (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hx q))
  rw [mul_zero]
  positivity

theorem innerCut_partner (hf : Measurable f) (hn : ∀ y, 0 ≤ f y)
    (hp : Expected volume (potential q f w) B) (hq : q ≤ γ) (hγ : γ < 0) (hρ : 0 < ρ) :
    Expected (spinLaw γ) (fun X => innerCut ρ |X.1| (f (partner w X))) (ρ^(γ-q)*B) := by
  let G := fun z : Velocity => innerCut ρ ‖z‖ (f (w-z))
  have hm : Measurable G :=
    innerCut_meas _ measurable_id.norm (hf.comp (measurable_const.sub measurable_id))
  have hi : Expected (powerLaw γ) G (ρ^(γ-q)*B) := by
    rw [powerLaw_expected]
    exact (hp.scale (Real.rpow_nonneg hρ.le _)).mono
      ((measurable_id.norm.pow_const _).mul hm) (fun _ =>
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (innerCut_nn _ _ (hn _)))
      (fun _ => innerCut_power hq hγ hρ (norm_nonneg _) (hn _))
  simpa only [G,spoke_norm,partner] using spinLaw_expected γ 0 hm hi

theorem innerCut_post (hf : Measurable f) (hn : ∀ y, 0 ≤ f y)
    (hp : Expected volume (potential q f w) B) (hq : q ≤ γ) (hγ : VerySoft γ)
    (hρ : 0 < ρ) (hs : FoldAngle s) :
    Expected (spinLaw γ) (fun X => innerCut ρ |X.1| (f (partner w X - kick s X)))
      (2*(ρ^(γ-q)*B)) := by
  have hi := innerCut_partner hf hn hp hq (show γ < 0 by linarith [hγ.2]) hρ
  have hb := (integral_nonneg fun _ => innerCut_nn _ _ (hn _)).trans hi.le
  obtain ⟨T,hT,hr,_,hP⟩ := gain_transform hs.half_pos γ
  have hm : Measurable (fun X : Spin => innerCut ρ |X.1| (f (partner w X - kick s X))) :=
    innerCut_meas ρ measurable_fst.abs
      (hf.comp ((continuous_partner continuous_const continuous_id).sub
        (continuous_kick continuous_const continuous_id)).measurable)
  refine (gain_upper_expected hT hi hm (fun _ => innerCut_nn _ _ (hn _))
    (zero_le_one.trans (hs.gain_ge hγ)) zero_le_one ?_).trans ?_
  · intro X
    rw [hr,hP,one_mul]
    by_cases hh : |X.1| ≤ ρ
    · have hl : |cos (s/2)*X.1| ≤ ρ := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans hh
      rw [innerCut,innerCut,if_pos hh,if_pos hl]
    rw [innerCut,if_neg hh]
    exact innerCut_nn _ _ (hn _)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (hs.gain_le hγ) hb

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
