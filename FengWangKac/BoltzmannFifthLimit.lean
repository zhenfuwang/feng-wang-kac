import FengWangKac.BoltzmannFifthTime

/-! # Removing the energy cutoff in the time average -/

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

theorem kept_bound (hn : 0 < n) (hγ : VerySoft γ) (V : Configuration n) :
    kept γ V ≤ n * FengWangKac.energy V := by
  have hp : 0 < FengWangKac.energy V := (Nat.cast_pos.mpr hn).trans_le (energy_ge_count V)
  have hc : high γ V ≤ FengWangKac.energy V * FengWangKac.energy V := by
    rw [high,show FengWangKac.energy V * FengWangKac.energy V =
        ∑ i, FengWangKac.energy V * bracket (V i)^2 from Finset.mul_sum ..]
    refine Finset.sum_le_sum fun i _ => ?_
    have hx : bracket (V i)^2 ≤ FengWangKac.energy V :=
      Finset.single_le_sum (f := fun j => bracket (V j)^2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
    rw [← pow_add,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (bracket_ge_one _) (by norm_num; linarith [hγ.2])
  unfold kept portion
  refine (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ n/FengWangKac.energy V)).trans_eq ?_
  field_simp

theorem kept_integrable (hf : PositiveDensity f)
    (h : Integrable (fun v => ‖v‖^2 * f v)) (hl : ParticleLaw f C a F)
    (hn : 0 < n) (hγ : VerySoft γ) : Integrable (fun V => kept γ V * F V) := by
  have hi : Integrable (fun V => FengWangKac.energy V * F V) := by
    simp_rw [FengWangKac.energy_eq,add_mul]
    exact (hl.integrable.const_mul _).add (total_energy hf h hl).1
  refine (hi.const_mul n).mono' ((smooth_kept hn γ).continuous.aestronglyMeasurable.mul
    hl.integrable.aestronglyMeasurable) ?_
  filter_upwards [hl.bounds] with V hV
  rw [Real.norm_of_nonneg (mul_nonneg (kept_nn γ V) hV.1),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (kept_bound hn hγ V) hV.1

theorem budget5_nn (b : Angular) (hf : PositiveDensity f) (I : ℝ) (ht : 0 ≤ t) :
    0 ≤ budget5 b f I t := by
  have hb := b.second_pos
  have hm : 0 ≤ ParticleFI.Marginal.moment f :=
    integral_nonneg (fun v => mul_nonneg (sq_nonneg _) (hf.pos v).le)
  have hn : 0 ≤ initial5 f := integral_nonneg fun v =>
    mul_nonneg (pow_nonneg (bracket_pos _).le _) (hf.pos v).le
  unfold budget5 allowance
  positivity

theorem kept_average (hz : Chain b γ f I Z)
    (h₂ : Integrable (fun v => ‖v‖^2 * f v))
    (h₅ : Integrable (fun v => fifth v * f v))
    (hn : 2 ≤ n) (ht : 0 ≤ t) :
    Expected (volume.restrict (Ioc 0 t)) (fun s => expect (Z n s) (kept γ))
      (n * budget5 b f I t) := by
  let μ := volume.restrict (Ioc (0:ℝ) t)
  let X := fun m s => expect (Z n s) (mask m * kept γ)
  have he m := masked_integral hz h₂ h₅ hn ht m
  have hp (m : ℕ) : 0 ≤ᵐ[μ] X m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact integral_nonneg_of_ae ((hz.full_law hn hs.1.le).nonneg.mono fun V hV =>
      mul_nonneg (mul_nonneg (mask_range m V).1 (kept_nn γ V)) hV)
  have hl : ∀ᵐ s ∂μ, Tendsto (fun m => X m s) atTop (𝓝 (expect (Z n s) (kept γ))) := by
    obtain ⟨_,_,hw⟩ := hz.equation
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hi := kept_integrable hz.density h₂ ((hw _ hn).law _ hs.1.le) (by omega) hz.soft
    simpa only [X,expect,Pi.mul_apply,mul_assoc] using weighted_limit hi
  have hu : liminf (fun m => ENNReal.ofReal (∫ s, X m s ∂μ)) atTop ≤
      ENNReal.ofReal (n*budget5 b f I t) :=
    liminf_le_of_frequently_le ((Eventually.of_forall fun m =>
      ENNReal.ofReal_le_ofReal (he m).le).frequently)
  obtain ⟨hi,hb⟩ := KacDiagonal.fatou_limit (fun m => (he m).integrable) hp hl
    (hu.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg n)
    (budget5_nn b hz.density I ht))).mp (hb.trans hu)⟩

end Late
end FengWangKac.Boltzmann
