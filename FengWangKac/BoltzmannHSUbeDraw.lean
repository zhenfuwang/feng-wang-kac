import FengWangKac.BoltzmannHSUbeTurn

/-! # Impact sampling for the weak transfer at a fixed second velocity -/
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

open Decay

def testImpact (ψ : Velocity → ℝ) (w : Velocity) (p : Impact) :=
  ψ (outgoing (w,p.1) p.2).2 - ψ p.1

theorem testImpact_meas (ha : UnitTest ψ) (w : Velocity) :
    Measurable (testImpact ψ w) :=
  (ha.meas.comp (continuous_outgoing.measurable.comp (fixFirst_meas w)).snd).sub
    (ha.meas.comp measurable_fst)

theorem testImpact_bound (ha : UnitTest ψ) (w : Velocity) (p : Impact) :
    ‖testImpact ψ w p‖ ≤ 1 :=
  abs_sub_le_iff.mpr ⟨(sub_le_self _ (ha.range p.1).1).trans (ha.range _).2,
    (sub_le_self _ (ha.range _).1).trans (ha.range p.1).2⟩

theorem testImpact_pair (W : Rate) (ψ : Velocity → ℝ) (v w : Velocity) :
    pairStep W ψ (v,w) = ∫ σ, W ((w,v),σ) * testImpact ψ w (v,σ) ∂surface := by
  let R : Orthogonal := LinearIsometryEquiv.neg ℝ
  have he := (turn_preserving R).integral_comp' (fun σ => W ((v,w),σ)*impact ψ ((v,w),σ))
  rw [pairStep,← he]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change W (Boltzmann.exchange ((w,v),σ)) * impact ψ (Boltzmann.exchange ((w,v),σ)) = _
  rw [W.exchange_eq,impact,after_exchange]
  rfl

theorem row_raw_int (hw : W.pair.Bounded R) (hf : Density f) (w : Velocity) :
    Integrable (fun p : Impact => W ((w,p.1),p.2)*f p.1) (volume.prod surface) := by
  have hm := (W.measurable.comp (fixFirst_meas w)).mul (hf.measurable.comp measurable_fst)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun v => (hw.integrable (w,v)).mul_const (f v),?_⟩
  refine (hf.integrable.const_mul R).mono'
    (hm.aestronglyMeasurable.norm.integral_prod_right') (ae_of_all _ fun v => ?_)
  change ‖∫ σ, ‖W ((w,v),σ)*f v‖ ∂surface‖ ≤ R * f v
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp_rw [norm_mul,Real.norm_of_nonneg (W.nonneg _),Real.norm_of_nonneg (hf.nonneg v)]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hw.bound (w,v)) (hf.nonneg v)

def testWeight (f ψ : Velocity → ℝ) (δ : ℝ) (w : Velocity) (p : Impact) :=
  Appendix.retained δ w p * (f p.1 * testImpact ψ w p)

theorem testWeight_meas (hf : Density f) (ha : UnitTest ψ) (δ : ℝ) (w : Velocity) :
    Measurable (testWeight f ψ δ w) :=
  (retained_measurable _ _).mul ((hf.measurable.comp measurable_fst).mul (testImpact_meas ha w))

theorem testWeight_int (hw : (cutoff b γ δ).pair.Bounded R) (hγ : VerySoft γ)
    (hf : Density f) (ha : UnitTest ψ) (w : Velocity) :
    Integrable (fun p => partnerRate b γ w p * testWeight f ψ δ w p) (volume.prod surface) := by
  have hi := (row_raw_int hw hf w).bdd_mul (testImpact_meas ha w).aestronglyMeasurable
    ⟨1,testImpact_bound ha w⟩
  refine hi.congr (ae_of_all _ fun p => ?_)
  dsimp only
  rw [testWeight,← mul_assoc (partnerRate _ _ _ _),retained_rate hγ]
  ring

theorem testWeight_draw (f ψ : Velocity → ℝ) (γ δ : ℝ) (w : Velocity) (s : ℝ) :
    (∫ X, testWeight f ψ δ w (impactMap w (X,s)) ∂spinLaw γ) =
      ∫ X, rowKick f ψ δ w s X ∂spinLaw γ := by
  refine integral_congr_ae ?_
  filter_upwards [spinLaw_pos γ] with X hx
  rw [impactMap,testWeight,retained_draw δ w s hx,testImpact,draw_outgoing w s hx,draw_partner]
  rfl

theorem row_draw (hw : (cutoff b γ δ).pair.Bounded R) (hγ : VerySoft γ)
    (hf : Density f) (ha : UnitTest ψ) (w : Velocity) :
    row (cutoff b γ δ) f ψ w = ∫ s, ∫ X, rowKick f ψ δ w s X ∂spinLaw γ ∂angleMeasure b := by
  have hm := testWeight_meas hf ha δ w
  have hi := testWeight_int hw hγ hf ha w
  have ht := (impact_integrable b γ w hm).mpr hi
  have he := impact_integral b γ w hm
  rw [integral_prod_symm _ ht,integral_prod _ hi] at he
  simp_rw [testWeight_draw f ψ γ δ w] at he
  rw [he,row]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [testImpact_pair,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [testWeight,← mul_assoc (partnerRate _ _ _ _),retained_rate hγ]
  ring

def Turns (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (B : ℝ) :=
  ∀ w : Velocity, ∃ G : ℝ → ℝ, Expected (angleMeasure b) G B ∧
    ∀ᵐ s ∂angleMeasure b, Expected (spinLaw γ) (bend f w s) (G s)

theorem Turns.row_bound (ht : Turns b γ f B) (hw : (cutoff b γ δ).pair.Bounded R)
    (hb : b.Folded) (hγ : VerySoft γ) (hf : Density f) (hd : 0 < δ) :
    RowBound (cutoff b γ δ) f B := by
  intro ψ ha w
  obtain ⟨G,hi,hh⟩ := ht w
  rw [row_draw hw hγ hf ha]
  refine (norm_integral_le_of_norm_le hi.integrable ?_).trans hi.le
  filter_upwards [angleMeasure_range hb,hh] with s hs hs'
  exact rowKick_bound hf ha hγ hd hs hs'

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
