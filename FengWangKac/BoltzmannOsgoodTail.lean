import FengWangKac.BoltzmannOsgoodTruncated

/-! # Geometric layer estimate for the integral of a clipped weak L1 function -/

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

/-- Weak L1 estimate on the specified interval. -/
def TailBound (s t : ℝ) (Z : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ L > 0, L * volume.real (Ioc s t ∩ {r | L < Z r}) ≤ ε

def capRate (Z : ℝ → ℝ) (L r : ℝ) := min (Z r) L

theorem capRate_int (hm : Measurable Z) (hn : ∀ r, 0 ≤ Z r) (hL : 0 ≤ L) (s t : ℝ) :
    IntegrableOn (capRate Z L) (Ioc s t) := by
  refine (integrableOn_const (C := L) measure_Ioc_lt_top.ne).mono'
    (hm.min measurable_const).aestronglyMeasurable ?_
  filter_upwards with r
  rw [capRate,Real.norm_of_nonneg (le_min (hn r) hL)]
  exact min_le_right _ _

theorem TailBound.layer (h : TailBound s t Z ε) (hm : Measurable Z) (hn : ∀ r, 0 ≤ Z r)
    (hB : 1 ≤ B) (hL : 0 < L) :
    (∫ r in Ioc s t, capRate Z (B*L) r) ≤ (∫ r in Ioc s t, capRate Z L r) + B*ε := by
  have hp := zero_lt_one.trans_le hB
  let D := {r | L < Z r}
  have hd : MeasurableSet D := measurableSet_lt measurable_const hm
  have hi : IntegrableOn (D.indicator (fun _ => B*L)) (Ioc s t) :=
    (integrableOn_const measure_Ioc_lt_top.ne).indicator hd
  have hv := capRate_int hm hn hL.le s t
  have he : (∫ r in Ioc s t, D.indicator (fun _ => B*L) r) ≤ B*ε := by
    rw [setIntegral_indicator hd,setIntegral_const,smul_eq_mul,mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h L hL) hp.le
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [← integral_add hv hi]
  refine integral_mono (capRate_int hm hn (mul_pos hp hL).le s t) (hv.add hi) ?_
  intro r
  dsimp only [capRate]
  by_cases hr : r ∈ D
  · rw [Set.indicator_of_mem hr]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left (le_min (hn _) hL.le))
  rw [Set.indicator_of_notMem hr,add_zero,min_eq_left (le_of_not_gt
    (show ¬ L < Z r from hr))]
  exact min_le_left _ _

theorem TailBound.clipped (h : TailBound s t Z ε) (hm : Measurable Z) (hn : ∀ r, 0 ≤ Z r)
    (hB : 1 ≤ B) (n : ℕ) :
    (∫ r in Ioc s t, capRate Z (B^n) r) ≤ volume.real (Ioc s t) + n*(B*ε) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul,add_zero]
    have hi : IntegrableOn (fun _ => (1:ℝ)) (Ioc s t) := integrableOn_const measure_Ioc_lt_top.ne
    have he := integral_mono (capRate_int hm hn zero_le_one s t) hi
      (fun r => min_le_right (Z r) 1)
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using he
  | succ n ih =>
    rw [pow_succ',Nat.cast_succ]
    have hp := zero_lt_one.trans_le hB
    exact (h.layer hm hn hB (pow_pos hp n)).trans ((add_le_add ih (le_refl (B*ε))).trans_eq (by ring))

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
