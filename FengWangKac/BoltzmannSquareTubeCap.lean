import FengWangKac.BoltzmannSquareTubeProject

/-! # A polynomial bound on the loss in a tube at a large radius -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.PacketsTest
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
open Packets Matching
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

def cap (b : Angular) (γ L : ℝ) :=
  largeFrequency b γ 1 + 30*L*angleMoment b 1

theorem tax_cap (hw : (largeRate b γ).pair.Bounded (largeFrequency b γ 1))
    (hL : 0 ≤ L) (hr : 1 ≤ R) :
    0 ≤ tax b γ L R ∧ tax b γ L R ≤ cap b γ L * R^6 := by
  have h₁ := angleMoment_nonneg b 1
  have h₂ := hw.nonneg
  have hr' := zero_lt_one.trans_le hr
  refine ⟨by unfold tax fee; positivity,?_⟩
  have hh : 1 + (3*R)^2 ≤ 10 * R^6 := by
    linarith only [one_le_pow₀ (n := 6) hr,
      pow_le_pow_right₀ hr (by decide : 2 ≤ 6)]
  unfold tax cap fee
  linarith only [le_mul_of_one_le_right h₂ (one_le_pow₀ (n := 6) hr),
    mul_le_mul_of_nonneg_right hh (mul_nonneg hL h₁)]

theorem cap_term {x : ℝ} (hx : 0 ≤ x) (h : x ≤ C^2 * s^2 / R^6) (hr : 0 < R)
    (hs : s ∈ Ioc (0:ℝ) 1) (hB : 0 ≤ B) (ht : B ≤ K * R^6) :
    B*x ≤ K*C^2*s := by
  have hK := nonneg_of_mul_nonneg_left (hB.trans ht) (pow_pos hr 6)
  calc
    _ ≤ K * R^6 * (C^2 * s^2 / R^6) :=
      mul_le_mul ht h hx (hB.trans ht)
    _ = K*C^2*s^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (show s^2 ≤ s by nlinarith [hs.1,hs.2]) (by positivity)

theorem change_bound (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hν : ν₀ < 1)
    (hf : LogSlice f c C a A L) (he : g =ᵐ[volume] f) (hg : PositiveDensity g)
    (hi : Integrable (Viscosity.difference g) (full b γ).law) (hr : 100 ≤ R) :
    (∫ p in tube R 6, averagedGain (largeRate b γ) g p) ≤
      (∫ p in tube R 6, change (full b γ) g p) +
      tax b γ L R * ((velocityLaw g).prod (velocityLaw g)).real (tube R 6) := by
  have hm : Integrable (change (full b γ) g) := (rows hi).integral_prod_left
  have hp : Integrable (product g g) := hg.integrable.mul_prod hg.integrable
  have hq := (plain hg).gain_int (largeRate_bounded hb hγ)
  have h := integral_mono_ae hq.integrableOn
    ((hm.add (hp.const_mul (tax b γ L R))).integrableOn)
    (compare_ae hb hγ hν hf he hg hi hr)
  rw [integral_add' hm.integrableOn (hp.const_mul _).integrableOn,integral_const_mul] at h
  rw [law_pair_mass hg.integrable hg.integrable (plain hg).nonneg (plain hg).nonneg
    (tube_open R 6).measurableSet]
  exact h

end Continuation.Fluctuation.PacketsTest
end FengWangKac.Boltzmann
