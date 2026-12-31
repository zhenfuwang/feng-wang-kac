import FengWangKac.BoltzmannPowerWeightMatrix

/-! # Spherical cancellation on each level of the polynomial weight -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
open Weighted
variable {X₀ Y₀ : ℝ}

theorem shell_floor_measurable : Measurable (floorWeight j₀) := by
  have hs := continuous_speed.measurable
  have he := continuous_energy.measurable
  unfold floorWeight midpoint margin allowance pairSize
  fun_prop

theorem floor_le_power (p : Pair) : floorWeight j₀ p ≤ pairSize p^(j₀+1) :=
  max_le (pow_nonneg (pairSize_pos _).le _)
    ((sub_le_self _ (margin_nonneg j₀ _)).trans
      (pow_le_pow_left₀ (midpoint_pos p).le (midpoint_le p) _))

theorem floor_grazing {n : ℕ} (hb : b.Folded) (ha : 0 < a) (hγ : VerySoft γ)
    (hm : Measurable P) (hn : ∀ x, 0 ≤ P x) (hk : 0 ≤ K)
    (he : ∀ p σ, P (p,σ) ≤ K * (pairBell a p * pairSize p ^ n) * (1 - cosine p σ)) :
    Integrable (fun x => floorWeight j₀ (before x) * P x) (full b γ).law := by
  have hw : Measurable (fun x => floorWeight j₀ (before x)) :=
    (shell_floor_measurable j₀).comp (show Measurable before from measurable_fst)
  refine grazing_integrable (m₀ := n+(j₀+1)) hb ha hγ (hw.mul hm) hk (fun ⟨p,σ⟩ => ?_)
  rw [abs_of_nonneg (mul_nonneg ((floor_nonneg j₀) _) (hn _))]
  exact (mul_le_mul ((floor_le_power j₀) p) (he p σ) (hn _) (pow_nonneg (pairSize_pos _).le _)).trans_eq
    (by dsimp only; rw [pow_add]; ring)

theorem section_floor (P : Event → ℝ) (b : Angular) (S : Shell) :
    circle b (sectionAt (fun x => floorWeight j₀ (before x) * P x) S) =
      ENNReal.ofReal (floorWeight j₀ (atDirection S pole)) * circle b (sectionAt P S) := by
  rw [circle,circle,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ⟨e,d⟩ => ?_
  have he := (floor_outgoing j₀) (atDirection S pole) e
  rw [outgoing_atDirection] at he
  simp only [sectionAt,eventOf,before,he]
  rw [ENNReal.ofReal_mul ((floor_nonneg j₀) _),mul_left_comm]

/-- A coefficient constant on each energy shell can be pulled through the
angular gap inequality before integrating the center and radial variables. -/
theorem floor_balance (hf : Datum f C a L) (hb : b.Folded) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    Integrable (fun x => floorWeight j₀ (before x) * balance γ f x) (full b γ).law ∧
      (∫ x, floorWeight j₀ (before x) * balance γ f x ∂(full b γ).law) ≤ 0 := by
  have hr := floor_grazing j₀ (n := 1) hb hf.decay hγ (measurable_remainder hf γ)
    (remainder_nonneg hf.density _) (by positivity : 0 ≤ 4*γ^2*C^2*L^2)
    (remainder_bound hf.slice γ)
  have ht := floor_grazing j₀ (n := 3) hb hf.decay hγ (measurable_dissipation hf)
    (dissipation_nonneg hf.density) (by positivity : 0 ≤ 8*C^2*L^2)
    (dissipation_bound hf.slice)
  have hw : Measurable (fun x => floorWeight j₀ (before x)) :=
    (shell_floor_measurable j₀).comp (show Measurable before from measurable_fst)
  have h₁ := ae_of_all (full b γ).law fun x => mul_nonneg ((floor_nonneg j₀) (before x))
    (remainder_nonneg hf.density γ x)
  have h₂ := ae_of_all (full b γ).law fun x => mul_nonneg ((floor_nonneg j₀) (before x))
    (dissipation_nonneg hf.density x)
  simp only [balance,mul_sub]
  refine ⟨hr.sub ht,?_⟩
  rw [integral_sub hr ht,sub_nonpos]
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae h₂)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hr h₁,ofReal_integral_eq_lintegral_ofReal ht h₂,
    shell_integral b γ (hw.mul (measurable_remainder hf γ)),
    shell_integral b γ (hw.mul (measurable_dissipation hf))]
  refine lintegral_mono fun S => ?_
  rw [(section_floor j₀),(section_floor j₀)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hg.fold.shell hd hf S) bot_le) bot_le

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
