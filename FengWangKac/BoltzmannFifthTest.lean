import FengWangKac.BoltzmannFifthTotal

/-! # A compactly supported fifth-moment test compatible with collision invariants -/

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

def moment5 (V : Configuration n) := ∑ i, fifth (V i)
def multiplier (m : ℕ) (V : Configuration n) := mask m V * portion V
def probe5 (m : ℕ) (V : Configuration n) := multiplier m V * moment5 V

theorem multiplier_nn (m : ℕ) (V : Configuration n) : 0 ≤ multiplier m V :=
  mul_nonneg (mask_range _ _).1 (portion_range _).1

theorem moment5_nn (V : Configuration n) : 0 ≤ moment5 V :=
  Finset.sum_nonneg (fun _ _ => pow_nonneg (bracket_pos _).le 5)

theorem probe5_range (m : ℕ) (V : Configuration n) :
    probe5 m V ∈ Set.Icc (0:ℝ) (moment5 V) :=
  ⟨mul_nonneg (multiplier_nn m V) (moment5_nn _),mul_le_of_le_one_left (moment5_nn _)
    (mul_le_one₀ (mask_range _ _).2 (portion_range V).1 (portion_range V).2)⟩

theorem smooth_fifth : ContDiff ℝ 2 fifth := by
  have hs : ContDiff ℝ 2 bracket :=
    (contDiff_const.add (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)).sqrt
      (fun v => by dsimp; positivity)
  exact hs.pow 5

theorem smooth_portion (hn : 0 < n) : ContDiff ℝ 2 (portion (n := n)) := by
  have hz (V : Configuration n) : FengWangKac.energy V ≠ 0 :=
    ((Nat.cast_pos.mpr hn).trans_le (energy_ge_count V)).ne'
  exact contDiff_const.div (contDiff_energy.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hz

theorem test (hn : 0 < n) (m : ℕ) : ∃ L, TestBound (probe5 (n := n) m) L := by
  have hm : ContDiff ℝ 2 (moment5 (n := n)) :=
    ContDiff.sum fun i _ => smooth_fifth.comp (contDiff_apply ℝ Velocity i)
  have he : probe5 (n := n) m = mask m * (portion * moment5) := by
    funext V
    simp only [probe5,multiplier,Pi.mul_apply,mul_assoc]
  rw [he]
  exact test_bound (mask_smooth _ ((smooth_portion hn).mul hm)) (mask_compact _ _)

theorem invariant (m : ℕ) (i j : Fin n) (V : Configuration n) (σ : Direction) :
    multiplier m (collide i j V σ) = multiplier m V := by
  simp only [multiplier,mask_invariant,portion,FengWangKac.energy_eq]
  rw [show (∑ k, ‖collide i j V σ k‖^2) = ∑ k, ‖V k‖^2 from
    congrArg Prod.snd (conserved i j V σ)]

theorem probe_jump (m : ℕ) (hij : i ≠ j) (V : Configuration n) (σ : Direction) :
    jumpDiff i j (probe5 m) V σ = multiplier m V *
      (pairSum fifth (outgoing (extract i j V) σ) - pairSum fifth (extract i j V)) := by
  rw [jumpDiff,probe5,probe5,invariant,← mul_sub,moment5,moment5,sum_collide fifth hij,
    decompose_sum fifth hij,add_sub_add_right_eq_sub]
  rfl

end Late
end FengWangKac.Boltzmann
