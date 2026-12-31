import FengWangKac.BoltzmannFifthExpected

/-! # A uniform upper bound on the masked fifth moment action -/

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

theorem smooth_kept (hn : 0 < n) (γ : ℝ) : ContDiff ℝ 2 (kept (n := n) γ) := by
  have hs : ContDiff ℝ 2 bracket :=
    (contDiff_const.add (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)).sqrt
      (fun v => by dsimp; positivity)
  have hh : ContDiff ℝ 2 (fun v => bracket v ^ (5+γ)) :=
    hs.rpow_const_of_ne (fun v => (bracket_pos v).ne')
  exact (smooth_portion hn).mul (ContDiff.sum fun i _ => hh.comp (contDiff_apply ℝ Velocity i))

theorem kept_test (hn : 0 < n) (γ : ℝ) (m : ℕ) :
    ∃ L, TestBound (mask (n := n) m * kept γ) L :=
  test_bound (mask_smooth _ (smooth_kept hn γ)) (mask_compact _ _)

theorem kept_int (hf : Integrable F) (hn : 0 < n) (γ : ℝ) (m : ℕ) :
    Integrable (fun V => (mask m V * kept γ V) * F V) := by
  obtain ⟨_,h⟩ := kept_test hn γ m
  exact hf.bdd_mul h.smooth.continuous.aestronglyMeasurable ⟨_,h.value⟩

theorem action5 (hz : Chain b γ f I Z) (h : Integrable (fun v => ‖v‖^2 * f v))
    (hn : 2 ≤ n) (ht : 0 ≤ t) (m : ℕ) :
    ParticleFI.Marginal.action b γ (Z n t) (probe5 m) ≤
      b.betaTwo / 2 * (n*allowance f I - expect (Z n t) (mask m * kept γ) / 64) := by
  obtain ⟨_,hl⟩ := test (show 0 < n by omega) m
  obtain ⟨_,_,hw⟩ := hz.equation
  have hf := hz.full_law hn ht
  have hi := (hf.master hz.first hz.soft (lip_of_test hl)).1
  have he := error_bound hz.density h ((hw _ hn).law _ ht) hf
  have hk := kept_int hf.integrable (by omega) γ m
  have hu := (he.integrable.sub (hk.div_const 64)).const_mul (b.betaTwo/2)
  refine le_trans (integral_mono_ae hi hu ?_) ?_
  · filter_upwards [hf.nonneg] with V hV
    dsimp
    rw [mul_comm (Z n t V)]
    refine le_trans (mul_le_mul_of_nonneg_right (generator5 hn hz.first hz.soft m V) hV) ?_
    exact le_of_eq (by ring)
  · simp only [Pi.sub_apply]
    rw [integral_const_mul,integral_sub he.integrable (hk.div_const _),integral_div]
    exact mul_le_mul_of_nonneg_left (sub_le_sub he.le le_rfl) (div_nonneg b.second_pos.le zero_le_two)

end Late
end FengWangKac.Boltzmann
