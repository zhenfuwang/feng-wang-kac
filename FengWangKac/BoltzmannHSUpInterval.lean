import FengWangKac.BoltzmannHSUoUniform
import FengWangKac.BoltzmannHSLpBounded

/-! # Strong lifespan from the singular set of any selected limit -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
/-- Existence on the entire closed initial interval in the logarithmic class. -/
def Solvable (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (T : ℝ) : Prop :=
  ∃ q c K r A B, q 0 = f ∧ LogSolution b γ q T c K r A B

theorem Solvable.extend (he : Solvable b γ f T) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    ∃ τ > T, Solvable b γ f τ := by
  obtain ⟨q,c,K,r,A,B,hi,hq⟩ := he
  have hC := (le_max_left C K).trans_lt (lt_add_one (max C K))
  have hK := (le_max_right C K).trans_lt (lt_add_one (max C K))
  obtain ⟨τ,hτ,p,d,U,s,F,hj,hp,he⟩ := datum_stopped hf hb hγ hC
    (hq.time.trans_lt (lt_add_one T))
  refine ⟨τ,?_,p,d,U,s,L+1,F,hj,hp⟩
  by_contra! ht
  have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le,ht⟩
  have heq := regular_unique hp (restrict_solution hq hτ') hb.folded hγ
    (hj.trans hi.symm) (right_mem_Icc.mpr hτ.1.le)
  have hn := he (ht.trans_lt (lt_add_one T))
  rw [heq] at hn
  exact no_contact hK (hq.slice τ hτ').bounds.upper_const hn

theorem Solvable.avoids (he : Solvable b γ f T) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u) :
    Disjoint (Icc 0 T) (singular u) := by
  obtain ⟨τ,hτ,q,c,K,r,A,B,hi,hq⟩ := he.extend hf hb S.soft
  apply disjoint_left.mpr
  rintro t ht ⟨ht',hn⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp isOpen_Ioo t
    (show t ∈ Ioo (0:ℝ) τ from ⟨ht',ht.2.trans_lt hτ⟩)
  refine hn ⟨δ,hδ,max K 1,lt_max_of_lt_right one_pos,fun s hs => ?_⟩
  have hs' := Ioo_subset_Icc_self (hd hs)
  filter_upwards [h.agreement hq hi hs'] with v hv
  exact hv.trans_le (((hq.slice s hs').bounds.upper_const v).trans (le_max_left _ _))

theorem solvable_iff (hf : Datum f C a L) (H : Balance γ ν₀ σ k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u) (hT : 0 < T) :
    Solvable b γ f T ↔ Disjoint (Icc 0 T) (singular u) := by
  refine ⟨fun he => he.avoids hf hb h,fun hs => ?_⟩
  obtain ⟨M,_,hm⟩ := limit_bound H hb h isCompact_Icc (fun _ hx => hx.1) hs
  obtain ⟨q,c,K,r,B,hi,hq,_⟩ := h.bounded hf hb hT
    ((ae_restrict_mem measurableSet_Icc).mono hm)
  exact ⟨q,c,K,r,L+1,B,hi,hq⟩

theorem first_iff (hf : Datum f C a L) (H : Balance γ ν₀ σ k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u) :
    IsLeast (singular u) t ↔
      0 < t ∧ ∀ T > 0, (Solvable b γ f T ↔ T < t) := by
  constructor
  · intro ht
    refine ⟨ht.1.1,fun T hT => (solvable_iff hf H hb h hT).trans ?_⟩
    exact ⟨fun hs => by_contra fun hle =>
      disjoint_left.mp hs ⟨ht.1.1.le,le_of_not_gt hle⟩ ht.1,
      fun hx => disjoint_left.mpr fun _ hy hz => (hy.2.trans_lt hx).not_ge (ht.2 hz)⟩
  rintro ⟨ht,hx⟩
  have hn : ¬Disjoint (Icc 0 t) (singular u) :=
    fun hs => (lt_irrefl t) ((hx t ht).mp ((solvable_iff hf H hb h ht).mpr hs))
  have hl : t ∈ lowerBounds (singular u) := by
    intro s hs
    by_contra! hst
    have hd := (solvable_iff hf H hb h hs.1).mp ((hx s hs.1).mpr hst)
    exact disjoint_left.mp hd ⟨hs.1.le,le_rfl⟩ hs
  obtain ⟨s,hs,hs'⟩ := not_disjoint_iff.mp hn
  exact ⟨(hs.2.antisymm (hl hs')) ▸ hs',hl⟩

/-- In particular, the first singular time does not depend on any choice of
subsequence or on the auxiliary angular perturbation in a scheme. -/
theorem first_independent (hf : Datum f C a L) (H : Balance γ ν₀ σ k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u)
    {S' : Viscosity.Scheme b γ f} {φ' : ℕ → ℕ} {u' : ℝ → Velocity → ℝ}
    (h' : S'.Limit φ' u') :
    IsLeast (singular u) t ↔ IsLeast (singular u') t :=
  (first_iff hf H hb h).trans (first_iff hf H hb h').symm

end FengWangKac.Boltzmann.Continuation.Partial
