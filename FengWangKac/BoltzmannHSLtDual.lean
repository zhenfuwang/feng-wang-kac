import FengWangKac.BoltzmannHSLtRead

/-! # Entropy control of bounded two-label observables -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized Viscosity
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Comparison

theorem exponential_loss (hs : 0 < s) (hx : 0 ≤ x) (hM : x ≤ M) :
    exp (s * x) - 1 ≤ s * exp (s * M) * x := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(s*x))) (exp_pos (s*x)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  have h' := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM hs.le)) (mul_nonneg hs.le hx)
  linarith

theorem entropy_test (h : EntropyPair X₁ X₂)
    {Y : Configuration n → ℝ} (ht : Test Y M) (hp : ∀ V, 0 ≤ Y V) (hs : 0 < s) :
    s * ∫ V, X₁ V * Y V ≤ totalEntropy X₁ X₂ +
        s * exp (s * M) * ∫ V, X₂ V * Y V := by
  have hi := h.integrable_left
  have hj := Integrable.of_integral_ne_zero (h.reference_mass.trans_ne one_ne_zero)
  have hk : Integrable (fun V => entropyDensity X₁ X₂ V - X₁ V) := h.integrable.sub hi
  have he : Integrable (fun V => entropyDensity X₁ X₂ V - X₁ V + X₂ V) := hk.add hj
  have hh := (ht.int hj).const_mul (s * exp (s * M))
  have hu : (∫ V, s * (X₁ V * Y V)) ≤ ∫ V,
      (entropyDensity X₁ X₂ V - X₁ V + X₂ V) + s * exp (s * M) * (X₂ V * Y V) := by
    refine integral_mono_ae ((ht.int hi).const_mul s) (he.add hh) ?_
    filter_upwards [h.nonneg,h.pos] with V hV hW
    have hv := ell_young hV hW (s * Y V)
    have hw := mul_le_mul_of_nonneg_left
      (exponential_loss hs (hp V) (le_abs_self _ |>.trans (ht.bound V))) hW.le
    unfold ell at hv
    unfold entropyDensity
    linarith only [hv,hw]
  rw [integral_const_mul,integral_add he hh,integral_add hk hj,
    integral_sub h.integrable hi,h.mass,h.reference_mass,sub_add_cancel,integral_const_mul] at hu
  exact hu

theorem deviation {J J' : Pair → ℝ} (h : Test J M) (h' : Test J' M) :
    Test (fun p => |J p - J' p|) (2*M) := by
  refine ⟨(h.measurable.sub h'.measurable).abs,mul_nonneg zero_le_two h.nonneg,fun p => ?_⟩
  rw [abs_abs,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h.bound _) (h'.bound _))

theorem test_change {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {F H K : Ω → ℝ} (hi : Integrable F ρ) (hp : ∀ᵐ z ∂ρ, 0 ≤ F z)
    (h : Test H M) (h' : Test K M) :
    |(∫ z, F z * H z ∂ρ) - (∫ z, F z * K z ∂ρ)| ≤ ∫ z, F z * |H z - K z| ∂ρ := by
  rw [← integral_sub (h.int hi) (h'.int hi)]
  refine abs_integral_le_integral_abs.trans_eq ?_
  refine integral_congr_ae (hp.mono fun z hz => ?_)
  simp only [← mul_sub,abs_mul,abs_of_nonneg hz]

theorem pair_change (hn : 2 ≤ n) (he : ExchangeableDensity X₁)
    (hf : PositiveDensity f) (hF : EntropyPair X₁ (tensorDensity f))
    (h : Test J₁ M) (h' : Test J₂ M) (hs : 0 < s) :
    (2*s) * |mean X₁ J₁ - mean X₁ J₂| ≤ 4 * normalizedEntropy X₁ (tensorDensity f) +
      s * exp (s * (2*M)) * ∫ p, product f f p * |J₁ p - J₂ p| := by
  have hm := hF.marginal hf hn
  have ha := test_change hm.integrable_left hm.nonneg (read_test h) (read_test h')
  have hb := entropy_test hm (read_test (deviation h h')) (fun _ => abs_nonneg _) hs
  rw [read_tensor hf.mass] at hb
  have hh := he.marginal_entropy hF hf (by decide : 0 < 2) hn
  norm_num at hh
  rw [marginal_mean hn he hf hF h,marginal_mean hn he hf hF h',← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  rw [← mul_assoc (2*s),show 2*s * (1/2) = s by ring]
  exact (mul_le_mul_of_nonneg_left ha hs.le).trans (hb.trans (add_le_add_right hh _))

end Comparison

end Continuation.PairLimit
end FengWangKac.Boltzmann
