module
public import IsingGraphCovers.Paper03.ExactCodes

/-! The uncoloured cubic encoding in Theorem D(iii). Each row lists
three neighbours in the 104-position template. Only the two last steps
of the paths go to another unit. -/
@[expose] public section
namespace IsingGraphCovers.Cubic
open Equiv Frames
abbrev Pos := Fin 104
abbrev Vertex (m : ℕ) := Cells 104 m
inductive Tag where
  | localEdge | outA | inA | outB | inB
  deriving DecidableEq

def reverse : Tag → Tag
  | .localEdge => .localEdge
  | .outA => .inA
  | .inA => .outA
  | .outB => .inB
  | .inB => .outB

def triple (a b c : Pos × Tag) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c

/-- Square 0–3, first path 4–49, second path 50–103. A path lists
four vertices per diamond, with the mark followed by its five-vertex
leaf gadget. Marks are at 20 and 70. -/
def row (i : Pos) : Fin 3 → Pos × Tag :=
  match i.val with
  | 0 => triple (1, .localEdge) (3, .localEdge) (4, .localEdge)
  | 1 => triple (0, .localEdge) (2, .localEdge) (50, .localEdge)
  | 2 => triple (1, .localEdge) (3, .localEdge) (49, .inA)
  | 3 => triple (2, .localEdge) (0, .localEdge) (103, .inB)
  | 4 => triple (0, .localEdge) (5, .localEdge) (6, .localEdge)
  | 5 => triple (4, .localEdge) (6, .localEdge) (7, .localEdge)
  | 6 => triple (4, .localEdge) (5, .localEdge) (7, .localEdge)
  | 7 => triple (5, .localEdge) (6, .localEdge) (8, .localEdge)
  | 8 => triple (7, .localEdge) (9, .localEdge) (10, .localEdge)
  | 9 => triple (8, .localEdge) (10, .localEdge) (11, .localEdge)
  | 10 => triple (8, .localEdge) (9, .localEdge) (11, .localEdge)
  | 11 => triple (9, .localEdge) (10, .localEdge) (12, .localEdge)
  | 12 => triple (11, .localEdge) (13, .localEdge) (14, .localEdge)
  | 13 => triple (12, .localEdge) (14, .localEdge) (15, .localEdge)
  | 14 => triple (12, .localEdge) (13, .localEdge) (15, .localEdge)
  | 15 => triple (13, .localEdge) (14, .localEdge) (16, .localEdge)
  | 16 => triple (15, .localEdge) (17, .localEdge) (18, .localEdge)
  | 17 => triple (16, .localEdge) (18, .localEdge) (19, .localEdge)
  | 18 => triple (16, .localEdge) (17, .localEdge) (19, .localEdge)
  | 19 => triple (17, .localEdge) (18, .localEdge) (20, .localEdge)
  | 20 => triple (19, .localEdge) (21, .localEdge) (26, .localEdge)
  | 21 => triple (20, .localEdge) (22, .localEdge) (25, .localEdge)
  | 22 => triple (21, .localEdge) (23, .localEdge) (24, .localEdge)
  | 23 => triple (22, .localEdge) (24, .localEdge) (25, .localEdge)
  | 24 => triple (22, .localEdge) (23, .localEdge) (25, .localEdge)
  | 25 => triple (23, .localEdge) (24, .localEdge) (21, .localEdge)
  | 26 => triple (20, .localEdge) (27, .localEdge) (28, .localEdge)
  | 27 => triple (26, .localEdge) (28, .localEdge) (29, .localEdge)
  | 28 => triple (26, .localEdge) (27, .localEdge) (29, .localEdge)
  | 29 => triple (27, .localEdge) (28, .localEdge) (30, .localEdge)
  | 30 => triple (29, .localEdge) (31, .localEdge) (32, .localEdge)
  | 31 => triple (30, .localEdge) (32, .localEdge) (33, .localEdge)
  | 32 => triple (30, .localEdge) (31, .localEdge) (33, .localEdge)
  | 33 => triple (31, .localEdge) (32, .localEdge) (34, .localEdge)
  | 34 => triple (33, .localEdge) (35, .localEdge) (36, .localEdge)
  | 35 => triple (34, .localEdge) (36, .localEdge) (37, .localEdge)
  | 36 => triple (34, .localEdge) (35, .localEdge) (37, .localEdge)
  | 37 => triple (35, .localEdge) (36, .localEdge) (38, .localEdge)
  | 38 => triple (37, .localEdge) (39, .localEdge) (40, .localEdge)
  | 39 => triple (38, .localEdge) (40, .localEdge) (41, .localEdge)
  | 40 => triple (38, .localEdge) (39, .localEdge) (41, .localEdge)
  | 41 => triple (39, .localEdge) (40, .localEdge) (42, .localEdge)
  | 42 => triple (41, .localEdge) (43, .localEdge) (44, .localEdge)
  | 43 => triple (42, .localEdge) (44, .localEdge) (45, .localEdge)
  | 44 => triple (42, .localEdge) (43, .localEdge) (45, .localEdge)
  | 45 => triple (43, .localEdge) (44, .localEdge) (46, .localEdge)
  | 46 => triple (45, .localEdge) (47, .localEdge) (48, .localEdge)
  | 47 => triple (46, .localEdge) (48, .localEdge) (49, .localEdge)
  | 48 => triple (46, .localEdge) (47, .localEdge) (49, .localEdge)
  | 49 => triple (47, .localEdge) (48, .localEdge) (2, .outA)
  | 50 => triple (1, .localEdge) (51, .localEdge) (52, .localEdge)
  | 51 => triple (50, .localEdge) (52, .localEdge) (53, .localEdge)
  | 52 => triple (50, .localEdge) (51, .localEdge) (53, .localEdge)
  | 53 => triple (51, .localEdge) (52, .localEdge) (54, .localEdge)
  | 54 => triple (53, .localEdge) (55, .localEdge) (56, .localEdge)
  | 55 => triple (54, .localEdge) (56, .localEdge) (57, .localEdge)
  | 56 => triple (54, .localEdge) (55, .localEdge) (57, .localEdge)
  | 57 => triple (55, .localEdge) (56, .localEdge) (58, .localEdge)
  | 58 => triple (57, .localEdge) (59, .localEdge) (60, .localEdge)
  | 59 => triple (58, .localEdge) (60, .localEdge) (61, .localEdge)
  | 60 => triple (58, .localEdge) (59, .localEdge) (61, .localEdge)
  | 61 => triple (59, .localEdge) (60, .localEdge) (62, .localEdge)
  | 62 => triple (61, .localEdge) (63, .localEdge) (64, .localEdge)
  | 63 => triple (62, .localEdge) (64, .localEdge) (65, .localEdge)
  | 64 => triple (62, .localEdge) (63, .localEdge) (65, .localEdge)
  | 65 => triple (63, .localEdge) (64, .localEdge) (66, .localEdge)
  | 66 => triple (65, .localEdge) (67, .localEdge) (68, .localEdge)
  | 67 => triple (66, .localEdge) (68, .localEdge) (69, .localEdge)
  | 68 => triple (66, .localEdge) (67, .localEdge) (69, .localEdge)
  | 69 => triple (67, .localEdge) (68, .localEdge) (70, .localEdge)
  | 70 => triple (69, .localEdge) (71, .localEdge) (76, .localEdge)
  | 71 => triple (70, .localEdge) (72, .localEdge) (75, .localEdge)
  | 72 => triple (71, .localEdge) (73, .localEdge) (74, .localEdge)
  | 73 => triple (72, .localEdge) (74, .localEdge) (75, .localEdge)
  | 74 => triple (72, .localEdge) (73, .localEdge) (75, .localEdge)
  | 75 => triple (73, .localEdge) (74, .localEdge) (71, .localEdge)
  | 76 => triple (70, .localEdge) (77, .localEdge) (78, .localEdge)
  | 77 => triple (76, .localEdge) (78, .localEdge) (79, .localEdge)
  | 78 => triple (76, .localEdge) (77, .localEdge) (79, .localEdge)
  | 79 => triple (77, .localEdge) (78, .localEdge) (80, .localEdge)
  | 80 => triple (79, .localEdge) (81, .localEdge) (82, .localEdge)
  | 81 => triple (80, .localEdge) (82, .localEdge) (83, .localEdge)
  | 82 => triple (80, .localEdge) (81, .localEdge) (83, .localEdge)
  | 83 => triple (81, .localEdge) (82, .localEdge) (84, .localEdge)
  | 84 => triple (83, .localEdge) (85, .localEdge) (86, .localEdge)
  | 85 => triple (84, .localEdge) (86, .localEdge) (87, .localEdge)
  | 86 => triple (84, .localEdge) (85, .localEdge) (87, .localEdge)
  | 87 => triple (85, .localEdge) (86, .localEdge) (88, .localEdge)
  | 88 => triple (87, .localEdge) (89, .localEdge) (90, .localEdge)
  | 89 => triple (88, .localEdge) (90, .localEdge) (91, .localEdge)
  | 90 => triple (88, .localEdge) (89, .localEdge) (91, .localEdge)
  | 91 => triple (89, .localEdge) (90, .localEdge) (92, .localEdge)
  | 92 => triple (91, .localEdge) (93, .localEdge) (94, .localEdge)
  | 93 => triple (92, .localEdge) (94, .localEdge) (95, .localEdge)
  | 94 => triple (92, .localEdge) (93, .localEdge) (95, .localEdge)
  | 95 => triple (93, .localEdge) (94, .localEdge) (96, .localEdge)
  | 96 => triple (95, .localEdge) (97, .localEdge) (98, .localEdge)
  | 97 => triple (96, .localEdge) (98, .localEdge) (99, .localEdge)
  | 98 => triple (96, .localEdge) (97, .localEdge) (99, .localEdge)
  | 99 => triple (97, .localEdge) (98, .localEdge) (100, .localEdge)
  | 100 => triple (99, .localEdge) (101, .localEdge) (102, .localEdge)
  | 101 => triple (100, .localEdge) (102, .localEdge) (103, .localEdge)
  | 102 => triple (100, .localEdge) (101, .localEdge) (103, .localEdge)
  | _ => triple (101, .localEdge) (102, .localEdge) (3, .outB)

set_option maxHeartbeats 1200000 in
theorem table : ∀ i : Pos,
    (∀ a : Fin 3, (row i a).1 ≠ i ∧ ∃ b : Fin 3,
      row (row i a).1 b = (i,reverse (row i a).2)) ∧
    (∀ a b : Fin 3, (row i a).1 = (row i b).1 → a = b) ∧
    (i ≠ 0 → ∃ a : Fin 3, (row i a).1 < i ∧ (row i a).2 = .localEdge) := by
  decide +kernel

variable {m : ℕ} (w : Wiring (Fin 2) m)

def step : Tag → Perm (Fin m)
  | .localEdge => 1
  | .outA => w 0
  | .inA => (w 0)⁻¹
  | .outB => w 1
  | .inB => (w 1)⁻¹

def nextAt (v : Vertex m) (a : Fin 3) : Vertex m :=
  ((row v.1 a).1,step w (row v.1 a).2 v.2)

theorem back (v : Vertex m) (a : Fin 3) : ∃ b, nextAt w (nextAt w v a) b = v := by
  obtain ⟨b,hb⟩ := ((table v.1).1 a).2
  refine ⟨b,?_⟩
  simp only [nextAt,hb]
  cases (row v.1 a).2 <;> simp [step,reverse]

def graph : SimpleGraph (Vertex m) where
  Adj u v := ∃ a, nextAt w u a = v
  symm := by
    constructor
    rintro u _ ⟨a,rfl⟩
    exact back w u a
  loopless := by
    constructor
    rintro u ⟨a,e⟩
    exact ((table u.1).1 a).1 (congrArg Prod.fst e)

theorem unique (v : Vertex m) {x y : Vertex m} (hx : (graph w).Adj v x)
    (hy : (graph w).Adj v y) (he : x.1 = y.1) : x = y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  rw [(table v.1).2.1 a b he]

open scoped Classical in
theorem regular : (graph w).IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  let f : Fin 3 → (graph w).neighborSet v := fun a => ⟨nextAt w v a,a,rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      exact (table v.1).2.1 a b (congrArg (fun z => z.val.1) h)
    rintro ⟨y,a,rfl⟩
    exact ⟨a,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective _ bij)).symm.trans (Fintype.card_fin _)

end IsingGraphCovers.Cubic
