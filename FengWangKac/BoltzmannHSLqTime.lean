import FengWangKac.BoltzmannHSLqMeasurable

/-! # Global time integrability of the physical Fisher dissipation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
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



theorem infinite_time {d : ℝ → ℝ≥0∞} {K : ℝ≥0∞} (hm : Measurable d)
    (hb : ∀ t ≥ 0, (∫⁻ r in Ioc 0 t, d r) ≤ K) :
    (∫⁻ r in Ioi 0, d r) ≤ K := by
  let A (n : ℕ) := (Ioc (0:ℝ) n).indicator d
  have hx (n) : Measurable (A n) := hm.indicator measurableSet_Ioc
  have hy : Monotone A := by
    intro n m hnm r
    apply Set.indicator_le_indicator_of_subset
    · exact Ioc_subset_Ioc_right (Nat.cast_le.mpr hnm)
    · exact bot_le
  have he : (Ioi (0:ℝ)).indicator d = fun r => ⨆ n, A n r := by
    funext r
    by_cases hr : 0 < r
    · obtain ⟨n,hn⟩ := exists_nat_ge r
      rw [Set.indicator_of_mem (mem_Ioi.mpr hr)]
      refine le_antisymm (le_iSup_of_le n ?_) (iSup_le fun i => ?_)
      · exact (Set.indicator_of_mem (show r ∈ Ioc (0:ℝ) n from ⟨hr,hn⟩) d).symm.le
      · exact Set.indicator_le_self _ _ _
    · have hp (n : ℕ) : r ∉ Ioc (0:ℝ) n := fun he => hr he.1
      simp only [Set.indicator_of_notMem (mt mem_Ioi.mp hr),A,Set.indicator_of_notMem (hp _),
        iSup_const]
  rw [← lintegral_indicator measurableSet_Ioi,he,lintegral_iSup hx hy]
  apply iSup_le
  intro n
  unfold A
  rw [lintegral_indicator measurableSet_Ioc]
  exact hb _ (Nat.cast_nonneg n)

theorem Scheme.Limit.total {S : Scheme b γ f} (h : S.Limit φ u) :
    (∫⁻ r in Ioi 0, center b γ (u r) (canonical (u r))) ≤
      2 * ENNReal.ofReal (Fisher.information f) := by
  apply infinite_time (center_meas b γ h.joint)
  exact fun _ ht => le_trans (le_add_self) (h.integrated ht)

end Continuation.Viscosity
end FengWangKac.Boltzmann
