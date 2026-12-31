import FengWangKac.BoltzmannHSUasTest

/-! # The hierarchy moments of a scalar observable under de Finetti mixing -/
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

def scalar (ψ h : Velocity → ℝ) := ∫ v, ψ v * h v

def average (Λ₀ : DeFinetti Y I) (ψ : Velocity → ℝ) (Φ : ℝ → ℝ) :=
  ∫ ξ, Φ (scalar ψ (Λ₀.f ξ)) ∂Λ₀.μ

def response (Λ₀ : DeFinetti Y I) (ψ : Velocity → ℝ) (W : Rate) (Φ : ℝ → ℝ) :=
  ∫ ξ, Φ (scalar ψ (Λ₀.f ξ)) * flow W (Λ₀.f ξ) ψ ∂Λ₀.μ

theorem SmoothProbe.scalar_range (hp : SmoothProbe ψ K M) (hh : Density h) :
    scalar ψ h ∈ Icc (0:ℝ) M := by
  have hM := (hp.range 0).1.trans (hp.range 0).2
  have hi : Expected volume h 1 := ⟨hh.integrable,hh.mass.le⟩
  exact ⟨integral_nonneg (fun v => mul_nonneg (hp.range v).1 (hh.nonneg v)),
    (((hi.scale hM).mono (hp.meas.mul hh.measurable) (fun v =>
      mul_nonneg (hp.range v).1 (hh.nonneg v)) (fun v =>
      mul_le_mul_of_nonneg_right (hp.range v).2 (hh.nonneg v))).le.trans_eq (mul_one _))⟩

theorem SmoothProbe.average_monomial (hp : SmoothProbe ψ K M) (Λ₀ : DeFinetti Y I)
    (k : ℕ) (hi : Integrable (Y k)) :
    average Λ₀ ψ (fun x => x^k) = expect (Y k) (tensorDensity ψ) := by
  obtain ⟨hr,_,R,_,_,hb⟩ := hp.tensor k
  rw [(exchange Λ₀ hr.continuous.measurable
    (hi.bdd_mul hr.continuous.aestronglyMeasurable ⟨R,hb⟩)).2]
  simp only [tensor_test,average,scalar]

theorem SmoothProbe.exchange_step (hp : SmoothProbe ψ K M) (Λ₀ : DeFinetti Y I)
    (hb : First b) (hγ : VerySoft γ) (hb' : FirstMoment b)
    (H₁ : FisherLaw (Y (k+2)) I) (i : Fin (k+1)) :
    Marginal.collision (full b γ) (Y (k+2))
      (tensorDensity ψ ∘ select (observe (k+1))) i.succ 0 =
    response Λ₀ ψ (full b γ) (fun x => x^k) := by
  obtain ⟨_,_,_,_,hl,_⟩ := hp.tensor (k+1)
  have hl' := hl.pull (observe (k+1))
  have hi := (H₁.integrated_step hb hγ (Fin.succ_ne_zero i) hl').1
  have hm := measurable_step (full b γ) i.succ 0 hl'.cont.measurable
  have hz := (exchange Λ₀ hm hi).2
  unfold Marginal.collision
  refine Eq.trans ?_ (hz.trans (integral_congr_ae ?_))
  · exact integral_congr_ae (ae_of_all _ fun V => mul_comm _ _)
  obtain ⟨J,_,_,hJ⟩ := Λ₀.fisher
  filter_upwards [hJ] with ξ hξ
  have hh := Λ₀.density ξ
  have he := hp.integrable hh hγ (inverse_rough hh hξ.2) (sq_nonneg _) hb'
  exact (tensor_collide he i).trans (mul_comm _ _)

theorem SmoothProbe.external_monomial (hp : SmoothProbe ψ K M) (Λ₀ : DeFinetti Y I)
    (hb : First b) (hγ : VerySoft γ) (hb' : FirstMoment b)
    (H₁ : FisherLaw (Y (k+2)) I) :
    external (full b γ) (Y (k+2)) (tensorDensity (N := k+1) ψ) =
      ((k:ℝ)+1)*response Λ₀ ψ (full b γ) (fun x => x^k) := by
  unfold external
  simp only [hp.exchange_step Λ₀ hb hγ hb' H₁,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
