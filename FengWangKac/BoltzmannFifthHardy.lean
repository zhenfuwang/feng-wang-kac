import FengWangKac.BoltzmannFifthProbe

/-! # The per-label Hardy bound with a weight depending on the other velocities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Late
open JointEntropyPair Sharp Sums InformationTheory LongTime Relaxation Appendix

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

theorem Passive.hardy (h : Passive i χ) (hs : HasWeakScore F P)
    (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hp : Integrable (fun V => ‖P V i‖^2 * F V))
    (hu : ContDiff ℝ 1 U) (he : ParticleFI.Independent i U) :
    Expected volume (fun V => χ V * ((‖V i-U V‖^2)⁻¹ * F V))
      (∫ V, χ V * (‖P V i‖^2 * F V)) := by
  obtain ⟨B,_,hb⟩ := ParticleFI.probe_bound hu he
  let M := ∫ V, χ V * (‖P V i‖^2 * F V)
  have hm : 0 ≤ M :=
    integral_nonneg_of_ae (hn.mono fun V hV => mul_nonneg (h.range V).1
      (mul_nonneg (sq_nonneg _) hV))
  let X := fun m V => χ V * (‖ParticleFI.probe U i m V‖^2 * F V)
  have hx (m : ℕ) := h.energy hs hi hn hp (ParticleFI.probe_regular hu i m).1
    (ParticleFI.probe_regular hu i m).2 (hb m)
  have h₀ (m : ℕ) : 0 ≤ᵐ[volume] X m :=
    hn.mono fun V hV => mul_nonneg (h.range V).1 (mul_nonneg (sq_nonneg _) hV)
  have ht : ∀ᵐ V ∂volume, Tendsto (fun m => X m V) atTop
      (𝓝 (χ V * ((‖V i-U V‖^2)⁻¹ * F V))) :=
    ae_of_all _ fun V => ((ParticleFI.probe_limit U i V).mul_const _).const_mul _
  have hd : Tendsto (fun m => M + 2*(B*√(scale m))*(∫ V,χ V*F V)) atTop (𝓝 M) := by
    simpa only [scale,sqrt_zero,mul_zero,zero_mul,add_zero] using
      (((tendsto_one_div_add_atTop_nhds_zero_nat.sqrt.const_mul B).const_mul 2).mul_const
        (∫ V,χ V*F V)).const_add M
  have hl : liminf (fun m => ENNReal.ofReal (∫ V, X m V)) atTop ≤ ENNReal.ofReal M := by
    refine le_trans (liminf_le_liminf (Eventually.of_forall fun m =>
      ENNReal.ofReal_le_ofReal (hx m).le)) ?_
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hd).liminf_eq.le
  obtain ⟨hj,hj'⟩ := KacDiagonal.fatou_limit (fun m => (hx m).integrable) h₀ ht
    (hl.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hj,(ENNReal.ofReal_le_ofReal_iff hm).mp (hj'.trans hl)⟩

theorem Passive.pair (h : Passive i χ) (hs : HasWeakScore F P)
    (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hp : Integrable (fun V => ‖P V i‖^2 * F V)) (hij : i ≠ j) :
    Expected volume (fun V => χ V * ((‖V i-V j‖^2)⁻¹ * F V))
      (∫ V, χ V * (‖P V i‖^2 * F V)) :=
  h.hardy hs hi hn hp (contDiff_apply ℝ Velocity j)
    (fun V u => Function.update_of_ne hij.symm u V)

end Late
end FengWangKac.Boltzmann
