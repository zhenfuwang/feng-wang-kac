import FengWangKac.BoltzmannHSUbfArc

/-! # Closure of the weak row condition under strong density approximation -/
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

theorem row_lipschitz (hw : W.pair.Bounded R) (ha : UnitTest ψ)
    (hf : Density f) (hg : Density g) (w : Velocity) :
    ‖row W f ψ w - row W g ψ w‖ ≤ R * velocityL1 f g := by
  have hi (h : Velocity → ℝ) (hh : Density h) :
      Integrable (fun v => h v * pairStep W ψ (v,w)) := by
    have hm : Measurable (fun v => pairStep W ψ (v,w)) :=
      (pairStep_meas W ha.meas).comp (measurable_id.prodMk measurable_const)
    exact (hh.integrable.bdd_mul hm.aestronglyMeasurable
      ⟨R,fun v => pairStep_bound hw ha (v,w)⟩).congr (ae_of_all _ fun _ => mul_comm _ _)
  rw [row,row,← integral_sub (hi f hf) (hi g hg),velocityL1,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((density_difference hf hg).integrable.const_mul _)
    (ae_of_all _ fun v => ?_)
  dsimp only
  rw [← sub_mul,norm_mul,mul_comm,Real.norm_eq_abs (f v-g v)]
  exact mul_le_mul_of_nonneg_right (pairStep_bound hw ha _) (abs_nonneg _)

theorem RowBound.closed (hw : W.pair.Bounded R) (hf : Density f)
    (hs : ∀ n, Density (seq n)) (hl : Tendsto (fun n => velocityL1 (seq n) f) atTop (𝓝 0))
    (hr : ∀ n, RowBound W (seq n) B) :
    RowBound W f B := by
  intro ψ ha w
  have ht : Tendsto (fun n => row W (seq n) ψ w) atTop (𝓝 (row W f ψ w)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hh := hl.const_mul R
    rw [mul_zero] at hh
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => row_lipschitz hw ha (hs n) hf w) hh
  exact le_of_tendsto ht.norm (Eventually.of_forall fun n => hr n ψ ha w)

/-- Smooth approximation with uniform translated bounds on the gradient. -/
def ApproximateGradient (γ : ℝ) (f : Velocity → ℝ) (B : ℝ) :=
  ∃ seq : ℕ → Velocity → ℝ,
    Tendsto (fun n => velocityL1 (seq n) f) atTop (𝓝 0) ∧
    ∀ n, Density (seq n) ∧ ContDiff ℝ 1 (seq n) ∧ GradientCost γ (seq n) B

theorem ApproximateGradient.row (hf : Density f) (hg : ApproximateGradient γ f B)
    (hb : FirstMoment b) (hγ : VerySoft γ) (m : ℕ) :
    RowBound (approximate b γ m) f (4*B*moment b) := by
  obtain ⟨seq,hl,hs⟩ := hg
  have hw := approximate_bounded hb.folded hγ m
  exact RowBound.closed hw hf (fun n => (hs n).1) hl fun n =>
    ((hs n).2.2.turns (hs n).2.1 hb hγ).row_bound hw hb.folded hγ (hs n).1 (fraction_range m).1

def GradientControl (γ : ℝ) (u : ℝ → Velocity → ℝ) :=
  ∀ T ≥ (0:ℝ), ∃ Z, IntegrableOn Z (Ioc 0 T) ∧
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) T), 0 ≤ Z r ∧ ApproximateGradient γ (u r) (Z r)

theorem GradientControl.rows (hg : GradientControl γ u) (H : S.Limit φ u) :
    Rows b γ u := by
  intro T hT
  obtain ⟨Z,hi,hh⟩ := hg T hT
  refine ⟨fun r => 4*Z r*moment b,(hi.const_mul _).mul_const _,?_⟩
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with r hr h
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) hr.1) S.base.nonneg,
    Eventually.of_forall fun _ => hr.2.row (H.density _ h.1.le) S.base S.soft _⟩

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
