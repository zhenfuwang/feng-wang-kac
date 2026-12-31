import FengWangKac.BoltzmannOsgoodPeak

/-! # A right-hand growth condition allowing a nonintegrable peak -/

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

def scaleEnvelope (A ε s r : ℝ) :=
  if s < r then (ε/(r-s))^A⁻¹ else 1

theorem scaleEnvelope_meas (A ε s : ℝ) : Measurable (scaleEnvelope A ε s) := by
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((measurable_const.div (measurable_id.sub measurable_const)).pow_const _) measurable_const

theorem scaleEnvelope_pos (he : 0 < ε) (A s r : ℝ) : 0 < scaleEnvelope A ε s r := by
  unfold scaleEnvelope
  split
  · exact Real.rpow_pos_of_pos (div_pos he (by linarith)) _
  exact zero_lt_one

theorem scaleEnvelope_pow {r : ℝ} (he : 0 < ε) (ha : 0 < A) (hr : s < r) :
    scaleEnvelope A ε s r ^ A = ε/(r-s) := by
  rw [scaleEnvelope,if_pos hr,← Real.rpow_mul (div_pos he (sub_pos.mpr hr)).le,
    inv_mul_cancel₀ ha.ne', Real.rpow_one]

theorem scaleEnvelope_tail (he : 0 < ε) (ha : 0 < A) (s t : ℝ) :
    TailBound s t (fun r => scaleEnvelope A ε s r ^ A) ε := by
  intro L hL
  have hs : Ioc s t ∩ {r | L < scaleEnvelope A ε s r ^ A} ⊆ Ioc s (s+ε/L) := by
    rintro r ⟨hr,hh⟩
    change L < scaleEnvelope A ε s r ^ A at hh
    rw [scaleEnvelope_pow he ha hr.1,lt_div_iff₀ (sub_pos.mpr hr.1)] at hh
    refine ⟨hr.1,?_⟩
    have ht := (lt_div_iff₀ hL).mpr (show (r-s)*L < ε by linarith only [hh])
    linarith
  have hm := measureReal_mono (μ := volume) hs measure_Ioc_lt_top.ne
  rw [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right (div_pos he hL).le),
    add_sub_cancel_left] at hm
  exact (mul_le_mul_of_nonneg_left hm hL.le).trans_eq (mul_div_cancel₀ _ hL.ne')

/-- The scaled essential peak vanishes from the right at every time.
No left-hand limit or bound at the time itself is imposed. -/
def RightDecayAt (A : ℝ) (u : ℝ → Velocity → ℝ) (s : ℝ) : Prop :=
  ∀ ε > 0, ∃ t > s, ∀ᵐ r ∂volume.restrict (Ioc s t),
    ∀ᵐ v ∂volume, (r-s)*(u r v)^A ≤ ε

theorem RightDecayAt.weak (h : RightDecayAt A u s) (H : S.Limit φ u)
    (ha : 0 < A) (hs : 0 ≤ s) : WeakPeakAt A u s := by
  intro ε he
  obtain ⟨t,ht,hh⟩ := h ε he
  refine ⟨t,ht,scaleEnvelope A ε s,scaleEnvelope_meas _ _ _,scaleEnvelope_pos he _ _,
    scaleEnvelope_tail he ha s t,?_⟩
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with r hr ht'
  filter_upwards [hr] with v hv
  apply (Real.rpow_le_rpow_iff ((H.density _ (hs.trans ht'.1.le)).nonneg v)
    (scaleEnvelope_pos he _ _ _).le ha).mp
  rw [scaleEnvelope_pow he ha ht'.1,le_div_iff₀ (sub_pos.mpr ht'.1),mul_comm]
  exact hv

def RightDecay (A : ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ s ≥ 0, RightDecayAt A u s

theorem RightDecay.weak (h : RightDecay A u) (H : S.Limit φ u)
    (ha : 0 < A) : WeakPeak A u :=
  fun s hs => (h s hs).weak H ha hs

theorem RightDecay.chaos (h : RightDecay (-γ-2) u) (H : S.Limit φ u)
    (hf : Appendix.Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hr : ν₀ < 2*(γ+3)) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  rcases hγ.2.eq_or_lt with he|ha
  · exact (inverseSquare_rows H he).chaos H hf hb hν hγ hg hd
  exact (h.weak H (by linarith)).chaos H hf hb hν hr hγ hg hd

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
