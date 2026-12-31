import FengWangKac.BoltzmannOsgoodWeak

/-! # Uniform chaos with one-sided weak L1 bounds on the peak of the limiting density -/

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
open Continuation.PairLimit
variable {T₀ f₀ L₂ R₁ r₀' α₀ Z₀ : ℝ}

/-- A measurable majorant can be chosen separately on arbitrarily short
right intervals. The estimate concerns the distribution function in time. -/
def WeakPeakAt (A : ℝ) (u : ℝ → Velocity → ℝ) (s : ℝ) : Prop :=
  ∀ ε > 0, ∃ t > s, ∃ Z : ℝ → ℝ, Measurable Z ∧ (∀ r, 0 < Z r) ∧
    TailBound s t (fun r => (Z r)^A) ε ∧
    ∀ᵐ r ∂volume.restrict (Ioc s t), ∀ᵐ v ∂volume, u r v ≤ Z r

def WeakPotentialAt (A κ : ℝ) (u : ℝ → Velocity → ℝ) (s : ℝ) : Prop :=
  ∃ K ≥ (0:ℝ), ∀ ε > 0, ∃ t > s, ∃ Z : ℝ → ℝ,
    Measurable Z ∧ (∀ r, 0 < Z r) ∧ TailBound s t (fun r => (Z r)^A) ε ∧
    ∀ᵐ r ∂volume.restrict (Ioc s t), PotentialBound (-2-κ) (u r) (K*(Z r)^κ)

theorem WeakPeakAt.potential (h : WeakPeakAt A u s) (H : S.Limit φ u)
    (hκ : κ ∈ Ioo (0:ℝ) 1) (hs : 0 ≤ s) : WeakPotentialAt A κ u s := by
  refine ⟨_,add_nonneg (Morrey.price_nonneg (-2-κ)) (referenceFI_nn H),fun ε he => ?_⟩
  obtain ⟨t,ht,Z,hm,hp,hb,hr⟩ := h ε he
  refine ⟨t,ht,Z,hm,hp,hb,?_⟩
  filter_upwards [hr,ae_restrict_mem measurableSet_Ioc] with r hh ht'
  have h₀ := hs.trans ht'.1.le
  exact bounded_potential (H.density r h₀) (inverse_of_limit H h₀) hκ (hp r) hh

theorem WeakPotentialAt.turns (h : WeakPotentialAt A κ u s) (H : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hA : A = -γ-2) (hκ : 0 < κ) (he : A ≤ κ) (hu : κ ≤ 2*A)
    (hν : ν₀ < splitExponent A κ) (hs : 0 ≤ s) : WeakTurnsAt b γ u s := by
  obtain ⟨K,hk,hh⟩ := h
  let B := max K (information f)
  have hB : 0 ≤ B := hk.trans (le_max_left _ _)
  refine ⟨_,turnPrice_nn hb.folded A κ hB,fun ε he' => ?_⟩
  obtain ⟨t,ht,Z,hm,hp,hd,hr⟩ := hh ε he'
  refine ⟨t,ht,fun r => (Z r)^A,hm.pow_const _,fun r => Real.rpow_nonneg (hp r).le _,hd,?_⟩
  filter_upwards [hr,ae_restrict_mem measurableSet_Ioc] with r hr ht'
  exact potential_turns H (hs.trans ht'.1.le) hb hA hκ he hu hν (hp r) (le_max_right _ _)
    (fun w => (hr w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (hp r).le _)))

theorem WeakPeakAt.control (h : WeakPeakAt (-γ-2) u s) (H : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (ha : γ < -2)
    (hr : ν₀ < 2*(γ+3)) (hs : 0 ≤ s) :
    ∃ t > s, ShortControl b γ u s t := by
  obtain ⟨κ,hκ,h₁,h₂,h₃⟩ := split_exists (show 0 < -γ-2 by linarith)
    (show ν₀ ∈ Ioo (0:ℝ) 1 from ⟨hb.exponent.1,hν⟩) (by linarith)
  exact ((h.potential H hκ hs).turns H hb rfl hκ.1 h₁ h₂ h₃ hs).control H ha hs

def WeakPeak (A : ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ s ≥ 0, WeakPeakAt A u s

def WeakPotential (A κ : ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ s ≥ 0, WeakPotentialAt A κ u s

theorem WeakPeak.potential (h : WeakPeak A u) (H : S.Limit φ u)
    (hκ : κ ∈ Ioo (0:ℝ) 1) : WeakPotential A κ u :=
  fun s hs => (h s hs).potential H hκ hs

theorem WeakPotential.turns (h : WeakPotential A κ u) (H : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hA : A = -γ-2) (hκ : 0 < κ) (he : A ≤ κ) (hu : κ ≤ 2*A)
    (hν : ν₀ < splitExponent A κ) : WeakTurns b γ u :=
  fun s hs => (h s hs).turns H hb hA hκ he hu hν hs

theorem WeakPeak.control (h : WeakPeak (-γ-2) u) (H : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (ha : γ < -2)
    (hr : ν₀ < 2*(γ+3)) : RightControl b γ u :=
  fun s hs => (h s hs).control H hb hν ha hr hs

theorem WeakPeak.chaos (h : WeakPeak (-γ-2) u) (H : S.Limit φ u)
    (hf : Appendix.Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hr : ν₀ < 2*(γ+3)) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  rcases hγ.2.eq_or_lt with he|ha
  · exact (inverseSquare_rows H he).chaos H hf hb hν hγ hg hd
  exact (h.control H hb hν ha hr).chaos H hf hb hν hγ hg hd

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
