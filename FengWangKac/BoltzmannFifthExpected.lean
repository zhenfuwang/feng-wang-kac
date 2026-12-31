import FengWangKac.BoltzmannFifthStep

/-! # Expected cost of the fifth moment test -/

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

def allowance (f : Velocity → ℝ) (I : ℝ) :=
  64 * (1 + ParticleFI.Marginal.moment f + 2*I^2)

theorem error_bound (hf : PositiveDensity f) (h : Integrable (fun v => ‖v‖^2 * f v))
    (hl : ParticleLaw f C a F) (hs : FisherLaw F I) :
    Expected volume (fun V => error V * F V) (n * allowance f I) := by
  obtain ⟨hi,he⟩ := total_energy hf h hl
  have ha : Expected volume (fun V => FengWangKac.energy V * F V)
      (n + (n:ℝ)*ParticleFI.Marginal.moment f) := by
    simp_rw [FengWangKac.energy_eq,add_mul]
    refine ⟨(hs.integrable.const_mul n).add hi,?_⟩
    rw [integral_add (hs.integrable.const_mul n) hi,integral_const_mul,hs.mass,he,mul_one]
  have hu := (ha.add ((total_hardy hs).scale (by norm_num : (0:ℝ) ≤ 2))).scale
    (by norm_num : (0:ℝ) ≤ 64)
  unfold error allowance
  simp_rw [mul_assoc (64:ℝ),add_mul,mul_assoc (2:ℝ)]
  exact hu.trans (by ring_nf; exact le_rfl)

def initial5 (f : Velocity → ℝ) := ∫ v, fifth v * f v

theorem initial_bound (hz : Chain b γ f I Z)
    (h : Integrable (fun v => fifth v * f v)) (hn : 2 ≤ n) (m : ℕ) :
    expect (Z n 0) (probe5 m) ≤ n * initial5 f := by
  obtain ⟨_,_,hw⟩ := hz.equation
  obtain ⟨_,hl⟩ := test (show 0 < n by omega) m
  have hm (i : Fin n) := tensorDensity_coordinate (g := fifth)
    hz.density.integrable hz.density.mass h i
  have he : Expected volume (fun V : Configuration n => moment5 V * tensorDensity f V)
      (n * initial5 f) := by
    simp only [moment5, Finset.sum_mul]
    refine ⟨integrable_finset_sum _ (fun j _ => (hm j).1),?_⟩
    rw [integral_finset_sum _ (fun j _ => (hm j).1)]
    simp [fun i => (hm i).2,initial5]
  refine le_trans (integral_mono_ae ((hz.full_law hn le_rfl).integrable.bdd_mul
    hl.smooth.continuous.aestronglyMeasurable ⟨_,hl.value⟩) he.integrable ?_) he.le
  filter_upwards [(hw n hn).initial] with V hv
  rw [hv]
  exact mul_le_mul_of_nonneg_right (probe5_range m V).2 (tensorDensity_pos hz.density.pos V).le

end Late
end FengWangKac.Boltzmann
