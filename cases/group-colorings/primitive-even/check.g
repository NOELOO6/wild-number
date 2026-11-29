# Run in this directory with GAP 4.16.1 and PrimGrp 4.0.3.
if LoadPackage("primgrp") <> true then Error("PrimGrp is required"); fi;
degrees := [16,20,22,26,28,32,34,38,40,44,46,52];;
survivors := [];;
for n in degrees do
    for i in [1..NrPrimitiveGroups(n)] do
        g := PrimitiveGroup(n,i);
        if 2*Size(g)>=Factorial(n) or IsElementaryAbelian(Socle(g)) then continue; fi;
        if n mod 4=0 and ForAny(GeneratorsOfGroup(g), x->SignPerm(x)=-1) then continue; fi;
        cls := Filtered(ConjugacyClasses(g), c->
            Order(Representative(c))=2 and NrMovedPoints(Representative(c))=n);
        if Sum(List(cls,Size))>=n-1 and
            Size(NormalClosure(g,Group(List(cls,Representative))))=Size(g) then
            Add(survivors,[n,i]);
        fi;
    od;
od;
expected := [];;
for q in [19,25,27,31,37,43] do
    if q mod 4=1 then g:=PGL(2,q); else g:=PSL(2,q); fi;
    if NrMovedPoints(g)<>q+1 then Error("projective degree"); fi;
    Add(expected,[q+1,PrimitiveIdentification(g)]);
od;
lines := SplitString(StringFile("classes.txt"),"\n");;
groups := [];; reps := [];; sizes := [];;
checkClassData := function(n,i,gs,rs,ss)
    local g,cs;
    g:=PrimitiveGroup(n,i);
    if Group(gs)<>g then Error("generator mismatch"); fi;
    cs:=Filtered(ConjugacyClasses(g), c->
        Order(Representative(c))=2 and NrMovedPoints(Representative(c))=n);
    if Length(cs)<>Length(rs) or not ForAll(cs,c->
        Number([1..Length(rs)],j->rs[j] in c and ss[j]=Size(c))=1) then
        Error("different fixed-point-free classes");
    fi;
end;;
for line in lines do
    v:=SplitString(line," ");
    if IsEmpty(v) then continue; fi;
    if v[1]="group" then
        if not IsEmpty(groups) then checkClassData(n,i,groups,reps,sizes); fi;
        n:=Int(v[2]); i:=Int(v[3]); Add(expected,[n,i]);
        groups:=[]; reps:=[]; sizes:=[];
    elif v[1]="generator" then
        Add(groups,PermList(List(v{[2..Length(v)]}, x->1+Int(x))));
    elif v[1]="class" then
        Add(reps,PermList(List(v{[3..Length(v)]}, x->1+Int(x))));
        Add(sizes,Int(v[2]));
    else Error("unknown data row"); fi;
od;
checkClassData(n,i,groups,reps,sizes);
if Set(expected)<>survivors or Length(expected)<>10 then Error("unexpected group"); fi;
Print("All 12 degrees checked, with six projective actions and four exceptional actions.\n");
QUIT;
