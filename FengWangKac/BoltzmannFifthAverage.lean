import FengWangKac.BoltzmannFifthCoordinate

/-! # A uniform time average above the energy exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Late
open JointEntropyPair Sharp Sums InformationTheory LongTime Relaxation

variable {n k m : ℕ} {i j : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {p : Pair} {σ : Direction} {V : Configuration n} {F G : Configuration n → ℝ}
variable {x y z h X Y S I : ℝ} {Z : ∀ n, ℝ → State n}
variable {μ : Measure Velocity} {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ}
variable {ξ η : Velocity} {ρ κ : ℝ} {ι : Type*}
open ParticleFI ParticleFI.Marginal
variable {P : Configuration n → Configuration n} {χ : Configuration n → ℝ}
variable {U H : Configuration n → Velocity}
variable {J : ℝ}

theorem superquadratic_average (hz : Chain b γ f I Z) (hf : TwoGaussians f c C a A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 2 ≤ n → ∀ i : Fin n, ∀ t : ℝ, 1 ≤ t →
      Expected (volume.restrict (Ioc 0 t))
        (fun s => ∫ V, bracket (V i) ^ (2+gain γ) * Z n s V) (t*M) := by
  obtain ⟨k,hk,hk'⟩ := choose_power hz.soft
  have hr : 0 ≤ reserve k f := integral_nonneg fun v =>
    mul_nonneg (pow_nonneg (bracket_pos v).le _) (hz.density.pos v).le
  refine ⟨budget5 b f I 1 + reserve k f,add_nonneg (budget5_nn b hz.density I zero_le_one) hr,?_⟩
  intro n hn i t ht
  have h₀ := zero_le_one.trans ht
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  let μ := volume.restrict (Ioc (0:ℝ) t)
  have hkep := (kept_average hz (energy_int hz.density hf)
    (moment_int hz.density hf (show 0 < 5 by decide)) hn h₀).scale (inv_nonneg.mpr hp.le)
  have hc : Expected μ (fun _ => reserve k f) (t*reserve k f) := by
    refine ⟨integrableOn_const measure_Ioc_lt_top.ne,?_⟩
    rw [show μ = volume.restrict (Ioc 0 t) by rfl,setIntegral_const,
      Real.volume_real_Ioc_of_le h₀,sub_zero,smul_eq_mul]
  have hu := hkep.add hc
  have he : ∀ᵐ s ∂μ, expect (Z n s) (atLabel γ i) ≤
      (n:ℝ)⁻¹ * expect (Z n s) (kept γ) + reserve k f :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => (coordinate hz hf hk hk' hn hs.1.le i).le
  have hi : Integrable (fun s => expect (Z n s) (atLabel γ i)) μ := by
    refine hu.integrable.mono' (label_measurable hz hf hn h₀ i) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,he] with s hs h
    have hm : 0 ≤ expect (Z n s) (atLabel γ i) := integral_nonneg_of_ae
      ((hz.full_law hn hs.1.le).nonneg.mono fun V hV => mul_nonneg (power_nn γ (V i)) hV)
    exact (Real.norm_of_nonneg hm).trans_le h
  refine ⟨hi,(integral_mono_ae hi hu.integrable he).trans (hu.le.trans ?_)⟩
  rw [inv_mul_cancel_left₀ hp.ne']
  have h₁ : 0 ≤ initial5 f := integral_nonneg fun v =>
    mul_nonneg (pow_nonneg (bracket_pos v).le _) (hz.density.pos v).le
  have hb := b.second_pos
  unfold budget5
  linarith only [mul_le_mul_of_nonneg_right ht
    (by positivity : (0:ℝ) ≤ 2*initial5 f/b.betaTwo)]

/-- The gain is positive for every very soft kernel. The constant may depend
on the gain through a higher moment of the datum. -/
theorem particles_average (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    0 < gain γ ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 2 ≤ n → ∀ i : Fin n, ∀ t : ℝ, 1 ≤ t →
      Expected (volume.restrict (Ioc 0 t)) (fun s => ∫ V, bracket (V i) ^ (2+gain γ) *
        particles hf hb.folded hγ n s V) (t*M) :=
  ⟨gain_pos hγ,superquadratic_average (chain hf hb hν hγ hg hd) hf.bounds⟩

end Late
end FengWangKac.Boltzmann
